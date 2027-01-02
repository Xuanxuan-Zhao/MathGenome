import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMConeParameter
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular P202Specs.SingularChains
open scoped unitInterval
open KTheoryFoundations.Topology.RelativeSimplexBoundary
open private Box centeredCube centeredCube_boundary prismPyramid prismPyramid_boundary
  pyramidSimplex pyramidSimplex_boundary pyramidMotion pyramidMotion_continuous
  pyramidMotion_zero pyramidMotion_one pyramidMotion_boundary coneLift coneProjection
  coneLift_projection prepend prependMap prepend_eq_face_zero prepend_succ_weight
  face_weight face_weight_missing
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary

universe u
namespace IndexGeometry.TOP05.EMConeParameter
private abbrev Q (n : ℕ) := Fin n → I
variable {n : ℕ} {U : BasedSpace.{u}}

private def splitLast (n : ℕ) : Q (n+1) ≃ₜ Box n × I where
  toFun x := (centeredCube n (Fin.init x), x (Fin.last n))
  invFun p := Fin.snoc ((centeredCube n).symm p.1) p.2
  left_inv x := by simp
  right_inv p := by simp
  continuous_toFun := ((centeredCube n).continuous.comp (continuous_init n)).prodMk
    (continuous_apply _)
  continuous_invFun := Continuous.finSnoc ((centeredCube n).symm.continuous.comp continuous_fst)
    continuous_snd

private theorem split_bd (x : Q (n+1)) :
    x ∈ Cube.boundary (Fin (n+1)) ↔
    (splitLast n x).2 = 0 ∨ (splitLast n x).2 = 1 ∨ ‖(splitLast n x).1.val‖ = 1 := by
  change _ ↔ x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 ∨ ‖(centeredCube n (Fin.init x)).val‖ = 1
  rw [← centeredCube_boundary]
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact .inr (.inr ⟨j, hi⟩)
    · exact hi.imp_right Or.inl
  · rintro (h | h | ⟨j,h⟩)
    · exact ⟨_, .inl h⟩
    · exact ⟨_, .inr h⟩
    · exact ⟨j.castSucc, h⟩

private theorem inFace (z : StandardSimplex (n+1)) (i : Fin (n+2))
    (hz : z.weights i = 0) : ∃ y, z = faceInclusion i y := by
  let y : StandardSimplex n := {
    weights := Finsupp.equivFunOnFinite.symm (fun j => z.weights (i.succAbove j))
    nonneg := fun j => z.nonneg _
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have h := z.total_of_fintype
      rw [Fin.sum_univ_succAbove _ i, hz, zero_add] at h
      exact h }
  refine ⟨y, ?_⟩
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j,rfl⟩
  · rw [face_weight_missing, hz]
  · rw [face_weight]; rfl

private def pull (e : Q n ≃ₜ Q n)
    (he : ∀ x, e x ∈ Cube.boundary (Fin n) ↔ x ∈ Cube.boundary (Fin n))
    (a : CubicalLoop n U) : CubicalLoop n U :=
  ⟨⟨fun x => a (e x), a.val.continuous.comp e.continuous⟩,
    fun x hx => GenLoop.boundary a _ ((he x).2 hx)⟩

private theorem pull_rel (e : Q n ≃ₜ Q n)
    (he : ∀ x, e x ∈ Cube.boundary (Fin n) ↔ x ∈ Cube.boundary (Fin n))
    {a b : CubicalLoop n U} (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (pull e he a) (pull e he b) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => H (p.1, e p.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := fun x => H.map_zero_left _
    map_one_left := fun x => H.map_one_left _
    prop' := fun t x hx => H.eq_fst t ((he x).2 hx) }⟩

private def reparam (U : BasedSpace.{u}) (e : Q n ≃ₜ Q n)
    (he : ∀ x, e x ∈ Cube.boundary (Fin n) ↔ x ∈ Cube.boundary (Fin n)) :
    Spaces.pi n U ≃ Spaces.pi n U := by
  have hi : ∀ x, e.symm x ∈ Cube.boundary (Fin n) ↔ x ∈ Cube.boundary (Fin n) :=
    fun x => by simpa using (he (e.symm x)).symm
  refine {
    toFun := Quotient.map (pull e he) (fun _ _ => pull_rel e he)
    invFun := Quotient.map (pull e.symm hi) (fun _ _ => pull_rel e.symm hi)
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    refine Quotient.inductionOn q fun a => congrArg Quotient.mk' ?_
    exact GenLoop.ext _ _ fun x => congrArg a (e.apply_symm_apply x)
  · intro q
    refine Quotient.inductionOn q fun a => congrArg Quotient.mk' ?_
    exact GenLoop.ext _ _ fun x => congrArg a (e.symm_apply_apply x)

private theorem deform (a b : CubicalLoop n U) (F : I × Q n → U)
    (hc : Continuous F) (h₀ : ∀ x, F (0,x) = a x) (h₁ : ∀ x, F (1,x) = b x)
    (hb : ∀ s x, x ∈ Cube.boundary (Fin n) → F (s,x) = U.point) :
    GenLoop.Homotopic a b :=
  ⟨{ toFun := F
     continuous_toFun := hc
     map_zero_left := h₀
     map_one_left := h₁
     prop' := fun s x hx => (hb s x hx).trans (GenLoop.boundary a x hx).symm }⟩

private theorem slide (c : Q n ≃ₜ StandardSimplex n)
    (hc : ∀ x, c x ∉ standardSimplexInterior n ↔ x ∈ Cube.boundary (Fin n))
    (H : C(I × StandardSimplex (n+1), U))
    (h1 : ∀ z, H (1,z) = U.point)
    (h0 : ∀ y, H (0, faceInclusion 0 y) = U.point)
    (hs : ∀ s (i : Fin (n+1)) y, H (s, faceInclusion i.succ y) = U.point)
    (a b : CubicalLoop (n+1) U)
    (ha : ∀ x, a x = H (0, prepend (x (Fin.last n)) (c (Fin.init x))))
    (hb : ∀ x, b x = H (x (Fin.last n), faceInclusion 0 (c (Fin.init x)))) :
    GenLoop.Homotopic a b := by
  let L : Q (n+1) → I := fun x => x (Fin.last n)
  let Y : Q (n+1) → StandardSimplex n := fun x => c (Fin.init x)
  have cl : Continuous L := continuous_apply _
  have cy : Continuous Y := c.continuous.comp (continuous_init n)
  have side (s t : I) (y : StandardSimplex n) (h : t = 1 ∨ y ∉ standardSimplexInterior n) :
      H (s, prepend t y) = U.point := by
    have hz : ∃ i : Fin (n+1), (prepend t y).weights i.succ = 0 := by
      rcases h with rfl | h
      · exact ⟨0, by rw [prepend_succ_weight]; norm_num⟩
      · change ¬ ∀ i, 0 < y.weights i at h
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact ⟨i, by rw [prepend_succ_weight, le_antisymm hi (y.nonneg i), mul_zero]⟩
    obtain ⟨i, hi⟩ := hz
    obtain ⟨z,hz⟩ := inFace _ _ hi
    rw [hz, hs]
  let K : I × I × Q (n+1) → U := fun p => H (p.1, prepend p.2.1 (Y p.2.2))
  have ck : Continuous K := H.continuous.comp (continuous_fst.prodMk
    ((prependMap n).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (cy.comp (continuous_snd.comp continuous_snd)))))
  have fixed (x : Q (n+1)) (hx : x ∈ Cube.boundary (Fin (n+1))) (s t : I)
      (h : (L x = 0 → s = 0 ∧ t = 0) ∧ (L x = 1 → s = 1 ∨ t = 1)) :
      K (s,t,x) = U.point := by
    change H (s, prepend t (Y x)) = _
    obtain ⟨i,hi⟩ := hx
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · exact side _ _ _ (.inr ((hc _).2 ⟨j,hi⟩))
    · rcases hi with hzero | hone
      · obtain ⟨rfl,rfl⟩ := h.1 hzero
        rw [prepend_eq_face_zero, h0]
      · rcases h.2 hone with rfl | ht
        · exact h1 _
        · exact side _ _ _ (.inl ht)
  let m : CubicalLoop (n+1) U :=
    ⟨⟨fun x => K (L x,L x,x), ck.comp (cl.prodMk (cl.prodMk continuous_id))⟩,
      fun x hx => fixed x hx _ _ ⟨fun h => ⟨h,h⟩, fun h => .inl h⟩⟩
  have cL : Continuous (fun p : I × Q (n+1) => L p.2) := cl.comp continuous_snd
  refine GenLoop.Homotopic.trans (g := m) ?_ (GenLoop.Homotopic.symm ?_)
  · refine deform a m (fun p => K (min p.1 (L p.2), L p.2, p.2))
      (ck.comp ((continuous_fst.min cL).prodMk (cL.prodMk continuous_snd))) ?_ ?_ ?_
    · intro x
      rw [min_eq_left (show (0 : I) ≤ L x from bot_le)]
      exact (ha x).symm
    · intro x
      rw [min_eq_right (show L x ≤ (1 : I) from le_top)]
      rfl
    · intro s x hx
      exact fixed x hx _ _ ⟨fun h => ⟨by rw [h, min_eq_right (show (0 : I) ≤ s from bot_le)],h⟩,
        fun h => .inr h⟩
  · refine deform b m (fun p => K (L p.2, min p.1 (L p.2), p.2))
      (ck.comp (cL.prodMk ((continuous_fst.min cL).prodMk continuous_snd))) ?_ ?_ ?_
    · intro x
      rw [min_eq_left (show (0 : I) ≤ L x from bot_le)]
      change H (L x, prepend 0 (Y x)) = _
      rw [prepend_eq_face_zero]
      exact (hb x).symm
    · intro x
      rw [min_eq_right (show L x ≤ (1 : I) from le_top)]
      rfl
    · intro s x hx
      exact fixed x hx _ _ ⟨fun h => ⟨h,by rw [h, min_eq_right (show (0 : I) ≤ s from bot_le)]⟩,
        fun h => .inl h⟩

/-- A fixed change of cube coordinates compares the bottom of the prism with
its zeroth face. The last coordinate parametrizes suspension. -/
theorem compare : CompareType.{u} := by
  intro n U c d hc hd
  let e := (centeredCube n).symm.trans c
  have he : ∀ y, e y ∉ standardSimplexInterior n ↔ ‖y.val‖ = 1 := by
    intro y
    change c ((centeredCube n).symm y) ∉ standardSimplexInterior n ↔ _
    rw [hc, centeredCube_boundary, Homeomorph.apply_symm_apply]
  let f := (splitLast n).trans ((prismPyramid n).trans (pyramidSimplex e))
  let r := f.trans d.symm
  have hr : ∀ x, r x ∈ Cube.boundary (Fin (n+1)) ↔ x ∈ Cube.boundary (Fin (n+1)) := by
    intro x
    rw [← hd]
    change d (d.symm (f x)) ∉ _ ↔ _
    rw [Homeomorph.apply_symm_apply]
    exact (pyramidSimplex_boundary e he _).trans
      ((prismPyramid_boundary _).trans (split_bd x).symm)
  refine ⟨reparam U r hr, ?_⟩
  intro H h1 h0 hs a b ha hb
  have base (z : StandardSimplex (n+1)) (hz : z ∉ standardSimplexInterior (n+1)) :
      H (0,z) = U.point := by
    have h := GenLoop.boundary a (d.symm z) ((hd _).mp (by simpa using hz))
    rwa [ha, Homeomorph.apply_symm_apply] at h
  let F : I × Q (n+1) → U :=
    fun p => H (0, pyramidSimplex e (pyramidMotion p.1 (splitLast n p.2)))
  have cf : Continuous F := H.continuous.comp (continuous_const.prodMk
    ((pyramidSimplex e).continuous.comp (pyramidMotion_continuous.comp'
      (continuous_fst.prodMk ((splitLast n).continuous.comp continuous_snd)))))
  have bd (s : I) (x : Q (n+1)) (hx : x ∈ Cube.boundary (Fin (n+1))) :
      F (s,x) = U.point :=
    base _ ((pyramidSimplex_boundary e he _).2
      (pyramidMotion_boundary s _ ((split_bd x).mp hx)))
  let m : CubicalLoop (n+1) U :=
    ⟨⟨fun x => F (0,x), cf.comp (continuous_const.prodMk continuous_id)⟩, bd 0⟩
  change (⟦pull r hr a⟧ : Spaces.pi (n+1) U) = ⟦b⟧
  apply Quotient.sound
  refine GenLoop.Homotopic.trans (g := m) (GenLoop.Homotopic.symm ?_)
    (slide c hc H h1 h0 hs m b ?_ hb)
  · refine deform m (pull r hr a) F cf (fun _ => rfl) ?_ bd
    intro x
    change H (0, pyramidSimplex e (pyramidMotion 1 (splitLast n x))) = a (d.symm (f x))
    rw [pyramidMotion_one, ha, Homeomorph.apply_symm_apply]
    rfl
  · intro x
    change H (0, coneLift e (pyramidMotion 0 (splitLast n x))) = _
    rw [pyramidMotion_zero]
    change H (0, coneLift e (coneProjection (centeredCube n (Fin.init x), x (Fin.last n)))) = _
    rw [coneLift_projection]
    simp [e]

end IndexGeometry.TOP05.EMConeParameter
