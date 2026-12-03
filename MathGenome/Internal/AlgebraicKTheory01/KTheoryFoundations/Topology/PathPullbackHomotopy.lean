import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullbackHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate

/-! Positive homotopy groups of the mapping-path pullback. -/

noncomputable section

open CategoryTheory
open scoped Topology unitInterval

universe u

namespace KTheoryFoundations.Topology

open private constPoint pointInclusion_weakEquivalence fiberPullbackHomeo compareKification
  homeomorphWeakEquivalence composeWeakEquivalences
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
open private basedMap_ext piSuccMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

/-- The image of the based path-fiber projection on positive homotopy groups
is the kernel of the map inducing that fiber. -/
theorem homotopyFiber_range_eq_ker {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (n : ℕ) :
    let p : BasedMap (fiberBasepoint f) x := ⟨fiberProjection f.map y, rfl⟩
    (piSuccMap n p).range = (piSuccMap n f).ker := by
  let p : BasedMap (fiberBasepoint f) x := ⟨fiberProjection f.map y, rfl⟩
  change (piSuccMap n p).range = (piSuccMap n f).ker
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    refine Quotient.inductionOn a fun b => ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap f (P202Specs.Topology.cubeMap p b)) =
      Quotient.mk _ GenLoop.const
    apply Quotient.sound
    refine ⟨⟨{
      toFun := fun q => (b q.2).val.2 q.1
      continuous_toFun := continuous_eval.comp
        (((continuous_snd.comp (continuous_subtype_val.comp b.val.continuous)).comp
          continuous_snd).prodMk continuous_fst)
      map_zero_left := fun t => (b t).property.1
      map_one_left := fun t => (b t).property.2
    }, ?_⟩⟩
    intro q t ht
    change (b t).val.2 q = f.map (b t).val.1
    rw [GenLoop.boundary b t ht]
    exact f.point.symm
  · intro a
    refine Quotient.inductionOn a fun b hb => ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap f b) = Quotient.mk _ GenLoop.const at hb
    obtain ⟨H⟩ := Quotient.exact hb
    let T : C(P202Specs.Topology.UnitCube (n + 1), C(I, Y)) :=
      (H.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
    let c : P202Specs.Topology.CubeMap (n + 1) (fiberBasepoint f) :=
      ⟨⟨fun t => ⟨(b t, T t), H.apply_zero t, H.apply_one t⟩,
          (b.val.continuous.prodMk T.continuous).subtype_mk _⟩,
        by
          intro t ht
          apply Subtype.ext
          refine Prod.ext (GenLoop.boundary b t ht) ?_
          apply ContinuousMap.ext
          intro s
          change H (s, t) = y
          exact (H.prop s t ht).trans ((congrArg f.map (GenLoop.boundary b t ht)).trans f.point)⟩
    refine ⟨Quotient.mk _ c, ?_⟩
    change Quotient.mk _ (P202Specs.Topology.cubeMap p c) = Quotient.mk _ b
    congr 1

open P202Specs.Topology (CubeMap UnitCube CubeBoundary)
open P202.Topology.DiskCylinder (cubeSucc cubeSucc_boundary)

/-- Injectivity of the fiber projection in degree `n+1` gives surjectivity
of the original map in degree `n+2`. The nullhomotopy in the fiber is a
family of paths in the target, whose two adjacent sides give the required
homotopy of representatives. -/
theorem piSuccMap_surjective_of_fiber_injective
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (n : ℕ)
    (hf : Function.Injective (piSuccMap n
      (⟨fiberProjection f.map y, rfl⟩ : BasedMap (fiberBasepoint f) x))) :
    Function.Surjective (piSuccMap (n + 1) f) := by
  intro z
  refine Quotient.inductionOn z fun b => ?_
  let split := cubeSucc (n + 1)
  let F : C(UnitCube (n + 1) × I, Y) :=
    b.val.comp ⟨split.symm, split.symm.continuous⟩
  have hF (t : UnitCube (n + 1) × I)
      (ht : t.1 ∈ CubeBoundary (n + 1) ∨ t.2 = 0 ∨ t.2 = 1) : F t = y := by
    apply GenLoop.boundary b
    exact (cubeSucc_boundary _ _).2 (by
      change (split (split.symm t)).1 ∈ CubeBoundary (n + 1) ∨
        (split (split.symm t)).2 = 0 ∨ (split (split.symm t)).2 = 1
      rwa [split.apply_symm_apply])
  let a : CubeMap (n + 1) (loopBasepoint y) :=
    ⟨⟨fun t => ⟨F.curry t, hF (t, 0) (Or.inr (Or.inl rfl)),
        hF (t, 1) (Or.inr (Or.inr rfl))⟩,
      continuous_induced_rng.mpr F.curry.continuous⟩,
      by
        intro t ht
        apply Path.ext
        funext s
        exact hF (t, s) (Or.inl ht)⟩
  let c := P202Specs.Topology.cubeMap (loopsToFiber f) a
  let p : BasedMap (fiberBasepoint f) x := ⟨fiberProjection f.map y, rfl⟩
  have hc : (Quotient.mk _ c : PiSucc n (fiberBasepoint f)) = Quotient.mk _ GenLoop.const := by
    apply hf
    change Quotient.mk _ (P202Specs.Topology.cubeMap p c) =
      Quotient.mk _ (P202Specs.Topology.cubeMap p GenLoop.const)
    congr 1
  obtain ⟨H⟩ := Quotient.exact hc
  have Hside (s : I) (t : UnitCube (n + 1)) (ht : t ∈ CubeBoundary (n + 1)) :
      H (s, t) = c t := H.prop s t ht
  let R := fun t : UnitCube (n + 2) => ((split t).2, (split t).1)
  have hR : Continuous R := continuous_swap.comp split.continuous
  let B : C(UnitCube (n + 2), X) := (fiberProjection f.map y).comp
    (H.toHomotopy.toContinuousMap.comp ⟨R, hR⟩)
  have hB (t : UnitCube (n + 2)) (ht : t ∈ CubeBoundary (n + 2)) : B t = x := by
    rcases (cubeSucc_boundary _ _).1 ht with h | h | h
    · change (H ((split t).2, (split t).1)).val.1 = x
      change (split t).1 ∈ CubeBoundary (n + 1) at h
      rw [Hside _ _ h]
      rfl
    · change (H ((split t).2, (split t).1)).val.1 = x
      change (split t).2 = 0 at h
      rw [h, H.apply_zero]
      rfl
    · change (H ((split t).2, (split t).1)).val.1 = x
      change (split t).2 = 1 at h
      rw [h, H.apply_one]
      rfl
  let B' : CubeMap (n + 2) x := ⟨B, hB⟩
  refine ⟨Quotient.mk _ B', ?_⟩
  change Quotient.mk _ (P202Specs.Topology.cubeMap f B') = Quotient.mk _ b
  apply Quotient.sound
  let P : C(I × UnitCube (n + 1), C(I,Y)) :=
    ⟨fun p => (H p).val.2,
      continuous_snd.comp (continuous_subtype_val.comp H.toHomotopy.continuous)⟩
  have hm : Continuous (fun p : I × I => p.1 * p.2) :=
    (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  let U : C(I × UnitCube (n + 2), Y) := ⟨
    fun q => P (R q.2) (q.1 * (split q.2).2),
    continuous_eval.comp ((P.continuous.comp (hR.comp continuous_snd)).prodMk
      (hm.comp (continuous_fst.prodMk (split.continuous.snd.comp continuous_snd))))⟩
  let V : C(I × UnitCube (n + 2), Y) := ⟨
    fun q => P (q.1 * (split q.2).2, (split q.2).1) (split q.2).2,
    continuous_eval.comp ((P.continuous.comp
      ((hm.comp (continuous_fst.prodMk (split.continuous.snd.comp continuous_snd))).prodMk
        (split.continuous.fst.comp continuous_snd))).prodMk
      (split.continuous.snd.comp continuous_snd))⟩
  let d : C(UnitCube (n + 2), Y) := ⟨
    fun t => P (R t) (split t).2,
    continuous_eval.comp ((P.continuous.comp hR).prodMk split.continuous.snd)⟩
  have side (t : UnitCube (n + 2)) (ht : t ∈ CubeBoundary (n + 2)) (s : I) :
      (U (s, t) = y) ∧ (V (s, t) = y) := by
    rcases (cubeSucc_boundary _ _).1 ht with h | h | h
    · change (H ((split t).2, (split t).1)).val.2 _ = y ∧
        (H (_, (split t).1)).val.2 _ = y
      change (split t).1 ∈ CubeBoundary (n + 1) at h
      rw [Hside _ _ h, Hside _ _ h]
      exact ⟨hF _ (Or.inl h), hF _ (Or.inl h)⟩
    · change (split t).2 = 0 at h
      change (H ((split t).2, (split t).1)).val.2 _ = y ∧
        (H (_, (split t).1)).val.2 _ = y
      simp only [h, mul_zero, H.apply_zero]
      exact ⟨hF _ (Or.inr (Or.inl rfl)), hF _ (Or.inr (Or.inl rfl))⟩
    · change (split t).2 = 1 at h
      change (H ((split t).2, (split t).1)).val.2 _ = y ∧
        (H (_, (split t).1)).val.2 _ = y
      simp only [h, H.apply_one]
      exact ⟨rfl, (H (s * 1, (split t).1)).property.2⟩
  have H₁ : (P202Specs.Topology.cubeMap f B').val.HomotopyRel d (CubeBoundary (n + 2)) := by
    refine ⟨⟨U, ?_, ?_⟩, ?_⟩
    · intro t
      change P (R t) (0 * (split t).2) = f.map (B t)
      rw [zero_mul]
      exact (H (R t)).property.1
    · intro t
      change P (R t) (1 * (split t).2) = P (R t) (split t).2
      rw [one_mul]
    · intro s t ht
      exact (side t ht s).1.trans
        (GenLoop.boundary (P202Specs.Topology.cubeMap f B') t ht).symm
  have H₂ : b.val.HomotopyRel d (CubeBoundary (n + 2)) := by
    refine ⟨⟨V, ?_, ?_⟩, ?_⟩
    · intro t
      change (H (0 * (split t).2, (split t).1)).val.2 (split t).2 = b t
      rw [zero_mul, H.apply_zero]
      change b (split.symm (split t)) = b t
      rw [split.symm_apply_apply]
    · intro t
      change P (1 * (split t).2, (split t).1) (split t).2 = P (R t) (split t).2
      rw [one_mul]
    · intro s t ht
      exact (side t ht s).2.trans (GenLoop.boundary b t ht).symm
  exact ⟨H₁.trans H₂.symm⟩

private def fiberInclusion {X T Y : TopCat.{u}} {x : X} {t : T} {y : Y}
    (f : BasedMap x y) (g : BasedMap t y) :
    C(HomotopyFiber f.map y, PathPullbackSpec.subspace (TopCat.ofHom f.map)
      (TopCat.ofHom g.map)) :=
  ⟨fun q => ⟨(q.val.1, t, q.val.2), q.property.1, q.property.2.trans g.point.symm⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

private theorem fiberInclusion_weakEquivalence {X T Y : TopCat.{u}} [ContractibleSpace T]
    {x : X} {t : T} {y : Y} (f : BasedMap x y) (g : BasedMap t y) :
    IsWeakEquivalence (fiberInclusion f g) := by
  let F : X ⟶ Y := TopCat.ofHom f.map
  let G : T ⟶ Y := TopCat.ofHom g.map
  let Q₀ := PathPullbackSpec.subspace F (constPoint Y y)
  let Q := PathPullbackSpec.subspace F G
  let e := fiberPullbackHomeo F y
  let b := constPoint T t
  obtain ⟨t₀, ⟨H⟩⟩ := id_nullhomotopic T
  have Ht : (ContinuousMap.id T).Homotopy (ContinuousMap.const T t) :=
    H.trans (by
      simpa only [ContinuousMap.comp_const, ContinuousMap.const_apply, ContinuousMap.id_apply]
        using H.symm.compContinuousMap (ContinuousMap.const T t))
  have h₁ : F ≫ 𝟙 Y = (𝟙 X) ≫ F := (Category.comp_id F).trans (Category.id_comp F).symm
  have h₂ : constPoint Y y ≫ 𝟙 Y = b ≫ G := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun _ => g.point.symm
  let k := PathPullbackSpec.map (f := F) (f' := F) (g := constPoint Y y) (g' := G)
    (𝟙 X) b (𝟙 Y) h₁ h₂
  have hk : IsWeakEquivalence k.hom := by
    apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
    exact PathPullback.map_hasRelativeCubeLifting _ b _ h₁ h₂
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
        (homeomorphWeakEquivalence (Homeomorph.refl X)))
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
        (pointInclusion_weakEquivalence t Ht))
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
        (homeomorphWeakEquivalence (Homeomorph.refl Y)))
  let v : C(Q₀, Q) := (fiberInclusion f g).comp (e.symm : C(Q₀, _))
  have hv : IsWeakEquivalence v := compareKification v k.hom (by ext q <;> rfl) hk
  have he : v.comp (e : C(_, Q₀)) = fiberInclusion f g := by
    apply ContinuousMap.ext
    intro q
    change fiberInclusion f g (e.symm (e q)) = fiberInclusion f g q
    rw [e.symm_apply_apply]
  rw [← he]
  exact composeWeakEquivalences _ _ (homeomorphWeakEquivalence e) hv

private theorem inducedGroup_bijective {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (h : BasedMap a b) (hh : IsWeakEquivalence h.map) (n : ℕ) :
    Function.Bijective (piSuccMap n h) := by
  obtain ⟨h, rfl⟩ := h
  exact hh.2 n a

/-- A based weak model of the pullback over a contractible space gives exactness
for the original first projection and the original map to the base. -/
theorem pathPullbackHomotopyExact : Specs.PathPullbackHomotopyExact.{u} := by
  intro P X T Y p x t y _ a f g Q q₀ proj c hc hproj n
  let q : BasedMap q₀ x := ⟨proj, rfl⟩
  let i : BasedMap (fiberBasepoint f) q₀ := ⟨fiberInclusion f g, rfl⟩
  let j : BasedMap (fiberBasepoint f) x := ⟨fiberProjection f.map y, rfl⟩
  have hqc : q.comp c = a := basedMap_ext hproj
  have hqi : q.comp i = j := basedMap_ext rfl
  have ha : piSuccMap n a = (piSuccMap n q).comp (piSuccMap n c) :=
    hqc ▸ piSuccMap_comp c q n
  have hj : piSuccMap n j = (piSuccMap n q).comp (piSuccMap n i) :=
    hqi ▸ piSuccMap_comp i q n
  have hcs := (inducedGroup_bijective c hc n).2
  have hi := inducedGroup_bijective i (fiberInclusion_weakEquivalence f g) n
  constructor
  · calc
      (piSuccMap n a).range = (piSuccMap n j).range := by
        rw [ha, hj, MonoidHom.range_comp, MonoidHom.range_comp,
          MonoidHom.range_eq_top.mpr hcs, MonoidHom.range_eq_top.mpr hi.2]
      _ = (piSuccMap n f).ker := homotopyFiber_range_eq_ker f n
  · intro hinj
    change Function.Injective (piSuccMap n a) at hinj
    rw [ha] at hinj
    have hq : Function.Injective (piSuccMap n q) :=
      Function.Injective.of_comp_right hinj hcs
    apply piSuccMap_surjective_of_fiber_injective f n
    change Function.Injective (piSuccMap n j)
    rw [hj]
    exact hq.comp hi.1

end KTheoryFoundations.Topology
