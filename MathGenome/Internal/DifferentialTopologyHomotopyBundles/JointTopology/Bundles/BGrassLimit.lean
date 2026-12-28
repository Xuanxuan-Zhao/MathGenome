import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointTopology.Bundles.Grass
open Frames Set Topology
open scoped unitInterval
variable {𝕜 : Type} [RCLike 𝕜] {r N : ℕ}

private theorem eval_cont (x : Std 𝕜 r) :
    Continuous (fun a : Stiefel 𝕜 r ↑N => a.eval x) := by
  have hc : Continuous (columns : Stiefel 𝕜 r ↑N → _) := continuous_induced_dom
  have e : x = ∑ j, x j • (Pi.single j 1 : Std 𝕜 r) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  simp only [map_sum, map_smul]
  exact continuous_finsetSum _ fun j _ => (continuous_const (y := x j)).smul ((continuous_apply j).comp hc)

private theorem plane_closed (w : Plane 𝕜 r ⊤) :
    IsClosed ({a : Stiefel 𝕜 r ↑N | spanMap (extend le_top a) = w}) := by
  obtain ⟨W, b, rfl⟩ := w
  let : FiniteDimensional 𝕜 (LinearMap.range b.eval) :=
    (fiberEquiv b).finiteDimensional
  have e : {a : Stiefel 𝕜 r ↑N | spanMap (extend le_top a) = (⟨_, b, rfl⟩ : Plane 𝕜 r ⊤)} =
      ⋂ x : Std 𝕜 r, (fun a : Stiefel 𝕜 r ↑N => a.eval x) ⁻¹' (LinearMap.range b.eval : Set _) := by
    ext a
    simp only [mem_ofPred_eq, spanMap, Plane.mk.injEq, extend, mem_iInter, mem_preimage,
      SetLike.mem_coe]
    constructor
    · intro h x
      rw [← h]
      exact ⟨x, rfl⟩
    · intro h
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨x, rfl⟩
        exact h x
      exact (fiberEquiv a).finrank_eq.symm.trans (fiberEquiv b).finrank_eq
  rw [e]
  exact isClosed_iInter fun x => (LinearMap.range b.eval).closed_of_finiteDimensional.preimage
    (eval_cont x)

theorem compactPlanes : Expected.compactPlanesType := by
  intro 𝕜 _ r K hK
  by_contra! h
  simp only [Set.not_subset] at h
  choose w hw hn using h
  let U (n : ℕ) := {x | ∀ i ≥ n, x ≠ w i}
  have avoid (n : ℕ) (a : Plane 𝕜 r ↑n) : extendPlane le_top a ∈ U n := by
    intro i hi he
    exact hn i ⟨extendPlane (WithTop.coe_le_coe.mpr hi) a, he⟩
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isClosed_compl_iff.mp
    apply isClosed_iSup_iff.mpr
    intro m
    apply isClosed_coinduced.mpr
    apply isClosed_coinduced.mpr
    let F (i : ℕ) := {a : Stiefel 𝕜 r ↑m | spanMap (extend le_top a) = w i}
    have eq : spanMap ⁻¹' (extendPlane (s := ↑m) le_top ⁻¹' (U n)ᶜ) =
        ⋃ i ∈ Set.Ico n m, F i := by
      ext a
      change (¬ ∀ i ≥ n, extendPlane le_top (spanMap a) ≠ w i) ↔ _
      simp only [mem_iUnion, mem_Ico, F, mem_ofPred_eq]
      push Not
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, ⟨hi, lt_of_not_ge fun hm =>
        avoid m (spanMap a) i hm he⟩, he⟩, fun ⟨i, hi, he⟩ => ⟨i, hi.1, he⟩⟩
    rw [eq]
    exact (Set.finite_Ico n m).isClosed_biUnion fun i _ => plane_closed (w i)
  have cover : K ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨n, a, rfl⟩ := exhaustPlane x
    exact mem_iUnion.mpr ⟨n, avoid n a⟩
  have mono : Monotone U := fun _ _ hle _ hx i hi => hx i (hle.trans hi)
  obtain ⟨i, hi⟩ := hK.elim_directed_cover U ho cover mono.directed_le
  exact hi (hw i) i le_rfl rfl

private def Supported {s : WithTop ℕ} (a : Stiefel 𝕜 r s) (n : ℕ) :=
  ∀ x i, n ≤ i → a.eval x i = 0

private theorem bounded (a : Stiefel 𝕜 r ↑N) : Supported a N := by
  obtain ⟨m, hm, hz, _⟩ := a.orth
  exact fun x i hi => hz x i ((WithTop.coe_le_coe.mp hm).trans hi)

private theorem pair_at {s : WithTop ℕ} (a : Stiefel 𝕜 r s) (h : Supported a N)
    (x y : Std 𝕜 r) :
    pairing (n := N) (fun i => a.eval x i.val) (fun i => a.eval y i.val) = pairing x y := by
  obtain ⟨m, _, hz, hp⟩ := a.orth
  let f (i : ℕ) := star (a.eval x i) * a.eval y i
  have pad (k : ℕ) (hk : k ≤ max N m) (hs : Supported a k) :
      (∑ i : Fin k, f i.val) = ∑ i ∈ Finset.range (max N m), f i := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono hk)
    intro i _ hi
    simp [f, hs y i (le_of_not_gt (mt Finset.mem_range.mpr hi))]
  exact ((pad N (le_max_left _ _) h).trans (pad m (le_max_right _ _) hz).symm).trans (hp x y)

private theorem lift_stage (a : Stiefel 𝕜 r ⊤)
    (h : spanMap a ∈ range (extendPlane (s := ↑N) le_top)) :
    a ∈ range (extend (s := ↑N) le_top) := by
  obtain ⟨⟨W, b, rfl⟩, he⟩ := h
  have e : LinearMap.range b.eval = LinearMap.range a.eval := congrArg Plane.space he
  have hs : Supported a N := by
    intro x i hi
    have hx : a.eval x ∈ LinearMap.range b.eval := e.symm ▸ (show a.eval x ∈ LinearMap.range a.eval from ⟨x,rfl⟩)
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact bounded b y i hi
  exact ⟨⟨a.eval, a.inj, N, le_rfl, hs, pair_at a hs⟩, rfl⟩

theorem compactFrames : Expected.compactFramesType := by
  intro 𝕜 _ r K hK
  have hc : Continuous (spanMap : Stiefel 𝕜 r ⊤ → _) := by
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    have he : Continuous (extendPlane (𝕜 := 𝕜) (r := r) (s := ↑n) le_top) :=
      continuous_iSup_rng (i := n) continuous_coinduced_rng
    exact he.comp (show Continuous (spanMap : Stiefel 𝕜 r ↑n → _) from continuous_coinduced_rng)
  obtain ⟨n, hn⟩ := compactPlanes (hK.image hc)
  exact ⟨n, fun a ha => lift_stage a (hn ⟨a, ha, rfl⟩)⟩

theorem compactOriented : Expected.compactOrientedType := by
  intro r K hK
  have hc : Continuous (forget : Oriented r ⊤ → _) := by
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    apply continuous_coinduced_dom.mpr
    have he : Continuous (extendPlane (𝕜 := ℝ) (r := r) (s := ↑n) le_top) :=
      continuous_iSup_rng (i := n) continuous_coinduced_rng
    exact he.comp (show Continuous (spanMap : Stiefel ℝ r ↑n → _) from continuous_coinduced_rng)
  obtain ⟨n, hn⟩ := compactPlanes (hK.image hc)
  refine ⟨n, ?_⟩
  intro a ha
  induction a using Quotient.inductionOn with
  | _ b =>
    obtain ⟨c, rfl⟩ := lift_stage b (hn ⟨_, ha, rfl⟩)
    exact ⟨orientedSpan c, rfl⟩

private def block (N : ℕ) : Std 𝕜 r →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x i := if h : N ≤ i ∧ i < N + r then x ⟨i-N, by omega⟩ else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by ext i; simp only [RingHom.id_apply, Pi.smul_apply]; split <;> simp

private theorem block_low (x : Std 𝕜 r) (i : Fin N) : block N x i.val = 0 := by
  simp [block, not_le.mpr i.isLt]

private theorem block_high (N : ℕ) (x : Std 𝕜 r) (i : Fin r) :
    block N x (N+i.val) = x i := by
  simp [block, i.isLt]

private theorem block_zero (x : Std 𝕜 r) (i : ℕ) (h : N+r ≤ i) :
    block N x i = 0 := by simp [block, not_lt.mpr h]

private theorem inj_pair (n : ℕ) (f : Std 𝕜 r →ₗ[𝕜] (ℕ → 𝕜))
    (h : ∀ x y, pairing (n := n) (fun i => f x i.val) (fun i => f y i.val) = pairing x y) :
    Function.Injective f := by
  intro x y e
  ext j
  have he := h (Pi.single j 1) x
  rw [e, h] at he
  simpa [pairing, Pi.single_apply] using he.symm

private def fresh (𝕜 : Type) [RCLike 𝕜] (r N : ℕ) : Stiefel 𝕜 r ↑(N+r) := by
  have h : ∀ x y : Std 𝕜 r, pairing (n := N+r) (fun i => block N x i.val)
      (fun i => block N y i.val) = pairing x y := by
    intro x y
    unfold pairing
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, block_low, block_high, star_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
  exact ⟨block N, inj_pair _ _ h, N+r, le_rfl, block_zero, h⟩

private def angle (t : I) := (t : ℝ) * (Real.pi / 2)

private def turn (t : I) (a : Stiefel 𝕜 r ↑N) : Stiefel 𝕜 r ↑(N+r) := by
  let c : 𝕜 := ↑(Real.cos (angle t))
  let d : 𝕜 := ↑(Real.sin (angle t))
  let f := c • a.eval + d • block N
  have hf (x : Std 𝕜 r) (i : ℕ) : f x i = c * a.eval x i + d * block N x i := rfl
  have lo (x : Std 𝕜 r) (i : Fin N) : f x i.val = c * a.eval x i.val := by
    rw [hf, block_low, mul_zero, add_zero]
  have hi (x : Std 𝕜 r) (i : Fin r) : f x (N+i.val) = d * x i := by
    rw [hf, block_high, bounded a x _ (Nat.le_add_right _ _), mul_zero, zero_add]
  have h : ∀ x y, pairing (n := N+r) (fun i => f x i.val)
      (fun i => f y i.val) = pairing x y := by
    intro x y
    have e := pair_at a (bounded a) x y
    unfold pairing at e ⊢
    rw [Fin.sum_univ_add]
    have cc : star c = c := RCLike.conj_ofReal _
    have dd : star d = d := RCLike.conj_ofReal _
    have trig : c*c + d*d = 1 := by
      simpa [c, d, pow_two] using congrArg (RCLike.ofReal : ℝ → 𝕜) (Real.cos_sq_add_sin_sq (angle t))
    simp only [Fin.val_castAdd, Fin.val_natAdd, lo, hi, star_mul, cc, dd]
    calc
      _ = c*c * (∑ i : Fin N, star (a.eval x i.val) * a.eval y i.val) +
          d*d * (∑ i, star (x i) * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
      _ = _ := by rw [e, ← add_mul, trig, one_mul]
  refine ⟨f, inj_pair _ _ h, N+r, le_rfl, ?_, h⟩
  intro x i hi'
  rw [hf, block_zero x i hi', bounded a x i (by omega)]
  simp

private theorem frame_ext {s : WithTop ℕ} {a b : Stiefel 𝕜 r s}
    (h : a.eval = b.eval) : a = b := by
  cases a
  cases b
  congr

private theorem turn_cont :
    Continuous (fun p : I × Stiefel 𝕜 r ↑N => turn p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  have hc : Continuous (columns : Stiefel 𝕜 r ↑N → _) := continuous_induced_dom
  have ha : Continuous angle := continuous_subtype_val.mul continuous_const
  change Continuous (fun p : I × Stiefel 𝕜 r ↑N =>
    (Real.cos (angle p.1) : 𝕜) • columns p.2 j +
    (Real.sin (angle p.1) : 𝕜) • block N (Pi.single j 1 : Std 𝕜 r))
  apply Continuous.add
  · refine Continuous.smul (f := fun p : I × Stiefel 𝕜 r ↑N => (Real.cos (angle p.1) : 𝕜)) (g := fun p => columns p.2 j) ?_ ?_
    · exact RCLike.continuous_ofReal.comp (Real.continuous_cos.comp (ha.comp continuous_fst))
    · exact (continuous_apply j).comp (hc.comp continuous_snd)
  · refine Continuous.smul (f := fun p : I × Stiefel 𝕜 r ↑N => (Real.sin (angle p.1) : 𝕜)) (g := fun _ => block N (Pi.single j 1 : Std 𝕜 r)) ?_ ?_
    · exact RCLike.continuous_ofReal.comp (Real.continuous_sin.comp (ha.comp continuous_fst))
    · exact continuous_const

private theorem turn_zero (a : Stiefel 𝕜 r ↑N) :
    extend le_top (turn 0 a) = extend le_top a := by
  apply frame_ext
  change (Real.cos (angle 0) : 𝕜) • a.eval +
    (Real.sin (angle 0) : 𝕜) • block N = a.eval
  simp [angle]

private theorem turn_one (a : Stiefel 𝕜 r ↑N) :
    extend le_top (turn 1 a) = extend le_top (fresh 𝕜 r N) := by
  apply frame_ext
  change (Real.cos (angle 1) : 𝕜) • a.eval +
    (Real.sin (angle 1) : 𝕜) • block N = block N
  simp [angle, Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem liftCompact {K : Set (Stiefel 𝕜 r ⊤)} (hK : IsCompact K) :
    ∃ (n : ℕ) (g : K → Stiefel 𝕜 r ↑n), Continuous g ∧ ∀ a, extend le_top (g a) = a.val := by
  obtain ⟨n, hn⟩ := compactFrames hK
  choose g hg using fun a : K => hn a.property
  have hc : Continuous (columns : Stiefel 𝕜 r ⊤ → _) := by
    apply continuous_iSup_dom.mpr
    intro m
    apply continuous_coinduced_dom.mpr
    exact (show Continuous (columns : Stiefel 𝕜 r ↑m → _) from continuous_induced_dom)
  have cg : Continuous g := by
    apply continuous_induced_rng.mpr
    apply (hc.comp continuous_subtype_val).congr
    intro a
    exact congrArg columns (hg a).symm
  exact ⟨n,g,cg,hg⟩

private theorem compose_family {A B D X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [TopologicalSpace X] (e : B → D) (f : I → A → B) (g : X → A)
    (he : Continuous e) (hf : Continuous (fun p : I × A => f p.1 p.2)) (hg : Continuous g) :
    Continuous (fun p : I × X => e (f p.1 (g p.2))) := by
  have cp : Continuous (fun p : I × X => (p.1, g p.2)) :=
    continuous_fst.prodMk (hg.comp continuous_snd)
  exact he.comp (hf.comp cp)

private theorem turn_cont_union {X : Type} [TopologicalSpace X] {n : ℕ}
    (g : X → Stiefel 𝕜 r ↑n) (cg : Continuous g) :
    Continuous (fun p : I × X => extend le_top (turn p.1 (g p.2))) := by
  have ce : Continuous (extend (𝕜 := 𝕜) (r := r) (s := ↑(n+r)) le_top) :=
    continuous_iSup_rng (i := n+r) continuous_coinduced_rng
  exact compose_family (extend (s := ↑(n+r)) le_top) (turn (N := n)) g ce turn_cont cg

theorem contractCompactFrames {K : Set (Stiefel 𝕜 r ⊤)} (hK : IsCompact K) :
    ∃ (u : Stiefel 𝕜 r ⊤) (H : C(I × K, Stiefel 𝕜 r ⊤)),
      (∀ a : K, H (0, a) = a.val) ∧ (∀ a : K, H (1, a) = u) := by
  obtain ⟨n,g,cg,hg⟩ := liftCompact hK
  let H : C(I × K, Stiefel 𝕜 r ⊤) :=
    ⟨fun p => extend le_top (turn p.1 (g p.2)), turn_cont_union g cg⟩
  refine ⟨extend le_top (fresh 𝕜 r n), H, ?_, ?_⟩
  · intro a
    change extend le_top (turn 0 (g a)) = a.val
    exact (turn_zero (g a)).trans (hg a)
  · intro a
    change extend le_top (turn 1 (g a)) = _
    exact turn_one (g a)

open P202Specs.Topology

private theorem trivial_class {X : Type} [TopologicalSpace X]
    (hc : ∀ {K : Set X}, IsCompact K →
      ∃ (u : X) (H : C(I × K, X)), (∀ a : K, H (0, a) = a.val) ∧ (∀ a : K, H (1, a) = u))
    {n : ℕ} {x : X} (a : CubeMap (n+1) x) : cubeClass a = 1 := by
  let K := insert x (range a.val)
  have hk : IsCompact K := (isCompact_range a.val.continuous).insert x
  obtain ⟨u, H, h0, h1⟩ := hc hk
  let b : K := ⟨x, Or.inl rfl⟩
  let f : UnitCube (n+1) → K := fun z => ⟨a.val z, Or.inr ⟨z,rfl⟩⟩
  have cf : Continuous f := a.val.continuous.subtype_mk _
  let d : Path x u :=
    { toFun := fun t => H (t, b)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := h0 b
      target' := h1 b }
  apply P202.Topology.DiskBoundaryFilling.cubeClass_eq_one_of_moving d a
  exact {
    toFun := fun p => H (p.1, f p.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (cf.comp continuous_snd))
    map_zero_left := fun z => h0 (f z)
    map_one_left := fun z => h1 (f z)
    boundary := fun t z hz => congrArg (fun q => H (t,q))
      (show f z = b from Subtype.ext (GenLoop.boundary a z hz)) }

theorem weakStiefel : Expected.weakStiefelType := by
  intro 𝕜 _ r
  constructor
  · refine ⟨⟨extend le_top (fresh 𝕜 r 0)⟩, ?_⟩
    intro x y
    have hk : IsCompact ({x,y} : Set (Stiefel 𝕜 r ⊤)) := (isCompact_singleton).insert x
    obtain ⟨u, H, h0, h1⟩ := contractCompactFrames hk
    have join (a : ({x,y} : Set (Stiefel 𝕜 r ⊤))) : Joined a.val u :=
      ⟨{ toFun := fun t => H (t,a)
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := h0 a
         target' := h1 a }⟩
    exact (join ⟨x, by simp⟩).trans (join ⟨y, by simp⟩).symm
  · intro n x
    have h (v : HigherPi (n+1) _ x) : v = 1 := by
      obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective v
      exact trivial_class contractCompactFrames a
    exact ⟨fun v w => (h v).trans (h w).symm⟩

end JointTopology.Bundles.Grass
