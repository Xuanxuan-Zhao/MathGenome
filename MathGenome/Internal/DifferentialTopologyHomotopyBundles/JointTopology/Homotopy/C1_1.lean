import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
universe u v w
namespace JointTopology.Homotopy.C1_1
open P202Specs.Topology P202.Topology Topology Set
open scoped unitInterval OnePoint

theorem representatives : Spec.representatives.{u} :=
  ⟨fun _ _ _ _ => cubeClass_surjective, higherClassEquality⟩

theorem operations : Spec.operations.{u} :=
  ⟨higherGroupConvention, fun _ _ _ _ a b => mul_comm a b⟩

theorem maps : Spec.maps.{u,v,w} :=
  ⟨higherInducedFormula, higherFunctoriality, higherBasedHomotopy⟩

theorem lowDegrees : Spec.lowDegrees.{u,v} :=
  ⟨higherPiOneFormula, higherComponents⟩

private def interiorIso : ℝ ≃o Ioo (0 : I) 1 :=
  (orderIsoIooNegOneOne ℝ).trans {
    toFun := fun z => by
      have ⟨h,k⟩ := z.property
      refine ⟨⟨(z.val + 1) / 2, by constructor <;> linarith⟩, ?_, ?_⟩
      · change (0 : ℝ) < (z.val + 1) / 2
        linarith
      · change (z.val + 1) / 2 < 1
        linarith
    invFun := fun z => by
      have h : (0 : ℝ) < z.val.val := z.property.1
      have k : z.val.val < 1 := z.property.2
      exact ⟨2 * z.val.val - 1, by constructor <;> linarith⟩
    left_inv := by intro z; apply Subtype.ext; dsimp; ring
    right_inv := by intro z; apply Subtype.ext; apply Subtype.ext; dsimp; ring
    map_rel_iff' := by
      intro a b
      change (a.val + 1) / 2 ≤ (b.val + 1) / 2 ↔ a.val ≤ b.val
      constructor <;> intro h <;> linarith }

private def inside (n : ℕ) : (Fin n → ℝ) → UnitCube n :=
  Pi.map (fun _ => Subtype.val ∘ interiorIso)

private theorem inside_open (n : ℕ) : IsOpenEmbedding (inside n) :=
  IsOpenEmbedding.piMap fun _ =>
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp interiorIso.toHomeomorph.isOpenEmbedding

private theorem inside_range (n : ℕ) (t : UnitCube n) :
    t ∈ range (inside n) ↔ t ∉ CubeBoundary n := by
  constructor
  · rintro ⟨a, rfl⟩ ⟨i, hi⟩
    exact hi.elim (interiorIso (a i)).property.1.ne' (interiorIso (a i)).property.2.ne
  · intro h
    have ht (i : Fin n) : t i ∈ Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne (bot_le : (0 : I) ≤ t i) (fun e => h ⟨i, .inl e.symm⟩),
       lt_of_le_of_ne (le_top : t i ≤ (1 : I)) (fun e => h ⟨i, .inr e⟩)⟩
    refine ⟨fun i => interiorIso.symm ⟨t i, ht i⟩, ?_⟩
    funext i
    exact congrArg Subtype.val (interiorIso.apply_symm_apply ⟨t i, ht i⟩)

private def collapse (n : ℕ) : UnitCube n → OnePoint (Fin n → ℝ) :=
  Function.extend (inside n) OnePoint.some (fun _ => ∞)

private theorem collapse_inside {n : ℕ} (a : Fin n → ℝ) :
    collapse n (inside n a) = ↑a :=
  (inside_open n).injective.extend_apply _ _ a

private theorem collapse_boundary {n : ℕ} (t : UnitCube n) :
    collapse n t = ∞ ↔ t ∈ CubeBoundary n := by
  constructor
  · intro e
    by_contra h
    obtain ⟨a, rfl⟩ := (inside_range n t).mpr h
    exact OnePoint.coe_ne_infty a ((collapse_inside a).symm.trans e)
  · intro h
    exact Function.extend_apply' _ _ t (fun he => (inside_range n t).mp he h)

private theorem collapse_preimage {n : ℕ} {s : Set (OnePoint (Fin n → ℝ))} (hs : ∞ ∉ s) :
    collapse n ⁻¹' s = inside n '' (OnePoint.some ⁻¹' s) := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, rfl⟩ := (inside_range n t).mpr (fun h =>
      hs ((collapse_boundary t).mpr h ▸ (show collapse n t ∈ s from ht)))
    exact ⟨a, show (↑a : OnePoint _) ∈ s from collapse_inside a ▸
      (show collapse n (inside n a) ∈ s from ht), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [mem_preimage, collapse_inside]
    exact ha

private theorem collapse_continuous (n : ℕ) : Continuous (collapse n) := by
  rw [continuous_def]
  intro s hs
  by_cases h : ∞ ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl,
      collapse_preimage (show ∞ ∉ sᶜ from fun k => k h), preimage_compl]
    exact (((OnePoint.isOpen_iff_of_mem h).mp hs).2.image (inside_open n).continuous).isClosed
  · rw [collapse_preimage h]
    exact (inside_open n).isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hs)

private theorem collapse_fiber {n : ℕ} (s t : UnitCube n)
    (h : collapse n s = collapse n t) : s = t ∨ collapse n s = ∞ := by
  by_cases hs : collapse n s = ∞
  · exact .inr hs
  obtain ⟨a, rfl⟩ := (inside_range n s).mpr (mt (collapse_boundary s).mpr hs)
  obtain ⟨b, rfl⟩ := (inside_range n t).mpr
    (mt (collapse_boundary t).mpr (fun e => hs (h.trans e)))
  rw [collapse_inside, collapse_inside] at h
  exact .inl (congrArg _ (OnePoint.coe_injective h))

private theorem collapse_surj (r : ℕ) : Function.Surjective (collapse (r+1)) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => 0, (collapse_boundary _).mpr ⟨0, .inl rfl⟩⟩
  | coe a => exact ⟨inside _ a, collapse_inside a⟩

section Descent
variable {n : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]
  {p : S} {q : C(UnitCube n, S)} (hq : IsQuotientMap q)
  (hb : ∀ t, q t = p ↔ t ∈ CubeBoundary n)
  (hf : ∀ s t, q s = q t → s = t ∨ q s = p)
  {X : Type u} [TopologicalSpace X] {x : X}

private def pullCube (f : PointedMap S X p x) : CubeMap n x :=
  ⟨f.map.comp q, fun t ht => (congrArg f.map ((hb t).mpr ht)).trans f.point⟩

include hq hf in
omit [T2Space S] in
private theorem pull_surjective :
    Function.Surjective (pullCube hb : PointedMap S X p x → CubeMap n x) := by
  intro a
  have ha : Function.FactorsThrough a.val q := by
    intro s t h
    rcases hf s t h with rfl | e
    · rfl
    exact (a.property s ((hb s).mp e)).trans
      (a.property t ((hb t).mp (h.symm.trans e))).symm
  have hp : hq.lift a.val ha p = x := by
    obtain ⟨t, ht⟩ := hq.surjective p
    rw [← ht]
    exact (ContinuousMap.congr_fun (hq.lift_comp a.val ha) t).trans (a.property t ((hb t).mp ht))
  exact ⟨⟨_, hp⟩, Subtype.ext (hq.lift_comp a.val ha)⟩

include hq hf in
private theorem pull_homotopy (f g : PointedMap S X p x) :
    Nonempty (CubeHomotopy (pullCube hb f) (pullCube hb g)) ↔ Nonempty (f.BasedHomotopy g) := by
  constructor
  · rintro ⟨H⟩
    let Q : C(I × UnitCube n, I × S) :=
      ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
    have hQ : IsQuotientMap Q := by
      refine .of_surjective_continuous ?_ Q.continuous
      rintro ⟨u, y⟩
      obtain ⟨t, rfl⟩ := hq.surjective y
      exact ⟨(u,t), rfl⟩
    let A : C(I × UnitCube n, X) := ⟨H, H.continuous⟩
    have hA : Function.FactorsThrough A Q := by
      rintro ⟨u,s⟩ ⟨v,t⟩ h
      obtain ⟨rfl, e⟩ := Prod.mk.inj (show (u, q s) = (v, q t) from h)
      rcases hf s t e with rfl | k
      · rfl
      exact (H.eq_fst u ((hb s).mp k)).trans ((congrArg f.map e).trans
        (H.eq_fst u ((hb t).mp (e.symm.trans k))).symm)
    let B := hQ.lift A hA
    have lift_eq (u : I) (t : UnitCube n) : B (u, q t) = H (u, t) :=
      ContinuousMap.congr_fun (hQ.lift_comp A hA) (u,t)
    refine ⟨{ toFun := B
              continuous_toFun := B.continuous
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro y
      obtain ⟨t, rfl⟩ := hq.surjective y
      exact (lift_eq 0 t).trans (H.apply_zero t)
    · intro y
      obtain ⟨t, rfl⟩ := hq.surjective y
      exact (lift_eq 1 t).trans (H.apply_one t)
    · intro u y hy
      obtain ⟨t, rfl⟩ := hq.surjective y
      exact (lift_eq u t).trans (H.eq_fst u ((hb t).mp hy))
  · rintro ⟨H⟩
    exact ⟨{
      toFun := fun z => H (z.1, q z.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (q.continuous.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (q t)
      map_one_left := fun t => H.apply_one (q t)
      prop' := fun u t ht => H.eq_fst u (show q t ∈ ({p} : Set S) from (hb t).mpr ht) }⟩

end Descent

theorem spheres : Spec.spheres.{u} := by
  intro r
  let e : OnePoint (Fin (r + 1) → ℝ) ≃ₜ Spec.Sphere (r + 1) :=
    onePointEquivSphereOfFinrankEq (by simp)
  let q : C(UnitCube (r + 1), Spec.Sphere (r + 1)) :=
    ⟨e ∘ collapse _, e.continuous.comp (collapse_continuous _)⟩
  have hq : IsQuotientMap q :=
    .of_surjective_continuous (e.surjective.comp (collapse_surj r)) q.continuous
  have hb (t) : q t = e ∞ ↔ t ∈ CubeBoundary (r + 1) :=
    e.injective.eq_iff.trans (collapse_boundary t)
  have hf (s t) (h : q s = q t) : s = t ∨ q s = e ∞ :=
    (collapse_fiber s t (e.injective h)).imp_right (congrArg e)
  refine ⟨e ∞, q, hq, hb, hf, ?_⟩
  intro X _ x
  refine ⟨fun f => cubeClass (pullCube hb f), fun f => ⟨_, rfl, rfl⟩,
    cubeClass_surjective.comp (pull_surjective hq hb hf), ?_⟩
  intro f g
  exact (higherClassEquality _ _ _ _ _).trans (pull_homotopy hq hb hf f g)

end JointTopology.Homotopy.C1_1
