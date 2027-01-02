import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedSphereModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Convexity
open scoped unitInterval Simplicial
namespace IndexGeometry.TOP05.OrientedSphereModel
open OrthogonalSpec LinearizeSpec
universe u

open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
set_option backward.isDefEq.respectTransparency false

private lemma separate {X : BasedSpace.{u}} {t r : I} {x y : X}
    (ht : t ≠ 0) (ht' : t ≠ 1) (hx : x ≠ X.point)
    (he : suspMk X t x = suspMk X r y) : (t,x) = (r,y) := by
  let test : suspension X → Prop := Quot.lift (fun p : I × X => (t,x) = p)
    (by
      intro p q h
      have hn : ¬ (t = 0 ∨ t = 1 ∨ x = X.point) := by simp [ht, ht', hx]
      apply propext
      constructor
      · rintro rfl
        exact (hn h.1).elim
      · rintro rfl
        exact (hn h.2).elim)
  exact Eq.mp (congrArg test he) (show (t,x) = (t,x) from rfl)

section
variable (s : ∀ k, suspension (S.{u} k) ≃ₜ S (k+1))
    (hs : ∀ k, s k (suspension (S k)).point = (S (k+1)).point)
    (a : ∀ k, CubicalLoop k (S.{u} k))
    (ha : ∀ v, a 0 v = ULift.up (unit 0))
    (step : ∀ k v, a (k+1) v = s k (suspMk _ (v (Fin.last k)) (a k (Fin.init v))))
include hs ha step

private lemma cube_interior (k : ℕ) (v : Fin k → I) (hv : v ∉ Cube.boundary _) :
    a k v ≠ (S k).point ∧ ∀ w, a k v = a k w → v = w := by
  induction k with
  | zero =>
    rw [ha]
    exact ⟨(by intro h; cases h), fun _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨hn,hi⟩ := ih (Fin.init v) (by
      rintro ⟨i,h⟩
      exact hv ⟨i.castSucc,h⟩)
    have h0 : v (Fin.last k) ≠ 0 := fun e => hv ⟨_,.inl e⟩
    have h1 : v (Fin.last k) ≠ 1 := fun e => hv ⟨_,.inr e⟩
    rw [step]
    constructor
    · rw [← hs]
      intro h
      exact h0 (congrArg Prod.fst (separate h0 h1 hn
        (show suspMk _ _ _ = suspMk (S k) 0 (S k).point from (s k).injective h)))
    · intro w h
      rw [step] at h
      have e := separate h0 h1 hn ((s k).injective h)
      have ei := hi _ (congrArg Prod.snd e)
      have el := congrArg Prod.fst e
      change v (Fin.last k) = w (Fin.last k) at el
      exact (Fin.snoc_init_self v).symm.trans (by rw [ei, el, Fin.snoc_init_self])

private lemma covers (k : ℕ) (y : S.{u} k) (hy : y ≠ (S k).point) :
    ∃ v, a k v = y := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, (ha _).trans (ULift.ext ?_)⟩
    exact ((jzero y.down).resolve_left (fun e => hy (ULift.ext e))).symm
  | succ k ih =>
    obtain ⟨⟨t,x⟩,rfl⟩ := (s k).surjective y
    change s k (suspMk _ t x) ≠ _ at hy
    have hn : x ≠ (S k).point := fun h => hy
      ((congrArg (s k) (suspMk_eq_point (.inr (.inr h)))).trans (hs k))
    obtain ⟨v,hv⟩ := ih x hn
    refine ⟨Fin.snoc v t, ?_⟩
    rw [step, Fin.init_snoc, Fin.snoc_last, hv]
    rfl
end

variable {K : SSet.{u}} {a b : SimplexCategoryᵒᵖ}
abbrev Δ (n : SimplexCategoryᵒᵖ) := StdSimplex ℝ (Fin (n.unop.len+1))

private lemma nat_app {X Y : SSet.{u}} (g : X ⟶ Y) (f : a ⟶ b) (x : X.obj a) :
    g.app b (X.map f x) = Y.map f (g.app a x) := by
  exact ConcreteCategory.congr_hom (g.naturality f) x

theorem simplex_map (f : a ⟶ b) (x : K.obj a) (t : Δ b) :
    atSimplex K b (K.map f x) t =
    atSimplex K a x (StdSimplex.map f.unop t) := by
  unfold atSimplex
  exact congrArg (fun z => TopCat.toSSetObjEquiv (SSet.toTop.obj K) b z t)
    (nat_app (X := K) (Y := TopCat.toSSet.obj (SSet.toTop.obj K)) (sSetTopAdj.unit.app K) f x)

theorem simplex_star (p : pt ⟶ K) (n : SimplexCategoryᵒᵖ) (t : Δ n) :
    atSimplex K n (star p n) t = (realization K p).point := by
  let z := SSet.yonedaEquiv p
  let α : pt.obj n := Classical.ofNonempty
  have h : star p n = K.map (SSet.stdSimplex.objEquiv α).op z := by
    change p.app n α = _
    exact (congrArg (fun r : pt ⟶ K => r.app n α) (SSet.yonedaEquiv.symm_apply_apply p)).symm
  rw [h, simplex_map]
  apply congrArg (atSimplex K _ z)
  exact Subsingleton.elim _ _

open SimplexCategory
open KTheoryFoundations.Topology (exists_simplexMap_eq)
variable {n m : ℕ}

private lemma generate (Y : TopCat.{u}) (g : C(StdSimplex ℝ (Fin (n+1)), Y)) :
    ∃ (X : SSet.{u}) (x : X _⦋n⦌) (e : SSet.toTop.obj X ⟶ Y),
      (∀ t, e (atSimplex X _ x t) = g t) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (y : X.obj d), ∃ f : d.unop ⟶ ⦋n⦌, X.map f.op x = y) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (y z : X.obj d),
        (∀ t, e (atSimplex X d y t) = e (atSimplex X d z t)) → y = z) := by
  let z := (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌)).symm g
  let A := SSet.Subcomplex.ofSimplex z
  let X : SSet.{u} := A
  let x : X _⦋n⦌ := ⟨z,SSet.Subcomplex.mem_ofSimplex_obj z⟩
  let e := (sSetTopAdj.homEquiv X Y).symm A.ι
  have ev (d : SimplexCategoryᵒᵖ) (y : X.obj d) (t : Δ d) :
      e (atSimplex X d y t) = TopCat.toSSetObjEquiv Y d (A.ι.app d y) t := by
    have h : sSetTopAdj.homEquiv X Y e = A.ι := Equiv.apply_symm_apply _ _
    exact congrArg (fun f => TopCat.toSSetObjEquiv Y d (f.app d y) t) h
  refine ⟨X,x,e,?_,?_,?_⟩
  · intro t
    rw [ev]
    exact congrArg (fun q : C(StdSimplex ℝ (Fin (n+1)), Y) => q t) ((TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌)).apply_symm_apply g)
  · intro d y
    obtain ⟨f,h⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff z y.val).mp y.property
    exact ⟨f,Subtype.ext h⟩
  · intro d y w hw
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv Y d).injective
    apply ContinuousMap.ext
    intro t
    exact (ev d y t).symm.trans ((hw t).trans (ev d w t))

private lemma onto (x : K _⦋n⦌)
    (gen : ∀ (d : SimplexCategoryᵒᵖ) (y : K.obj d), ∃ f : d.unop ⟶ ⦋n⦌, K.map f.op x = y) :
    Function.Surjective (atSimplex K _ x) := by
  intro y
  obtain ⟨d,z,⟨t⟩,rfl⟩ := exists_simplexMap_eq K y
  obtain ⟨f,rfl⟩ := gen _ z
  exact ⟨_,(simplex_map f.op x t).symm⟩

private lemma deg (x : K _⦋n⦌)
    (gen : ∀ (d : SimplexCategoryᵒᵖ) (y : K.obj d), ∃ f : d.unop ⟶ ⦋n⦌, K.map f.op x = y)
    (k : ℕ) (hk : n < k+1) (y : K _⦋k+1⦌) : ∃ i z, K.σ i z = y := by
  obtain ⟨f,rfl⟩ := gen _ y
  obtain ⟨i,g,h⟩ := eq_σ_comp_of_not_injective f (by
    intro hi
    have h : k+2 ≤ n+1 := by simpa using Fintype.card_le_of_injective _ hi
    omega)
  refine ⟨i,K.map g.op x,?_⟩
  rw [h,op_comp,Functor.map_comp]
  rfl

private lemma face_rep (t : StdSimplex ℝ (Fin (m+2))) (ht : ¬ ∀ i, 0 < t.weights i) :
    ∃ (i : Fin (m+2)) (r : StdSimplex ℝ (Fin (m+1))), StdSimplex.map (δ i) r = t := by
  obtain ⟨i,h⟩ := not_forall.mp ht
  have hz := le_antisymm (le_of_not_gt h) (t.weights_nonneg i)
  let w := Finsupp.comapDomain i.succAbove t.weights Fin.succAbove_right_injective.injOn
  have hw : Finsupp.mapDomain i.succAbove w = t.weights := by
    refine Finsupp.mapDomain_comapDomain _ Fin.succAbove_right_injective _ ?_
    intro j hj
    rw [Fin.range_succAbove]
    exact fun e => (Finsupp.mem_support_iff.mp hj) (by rw [show j = i from e,hz])
  refine ⟨i,⟨w,fun j => t.weights_nonneg _,?_⟩,StdSimplex.ext hw⟩
  have e := congrArg (fun a : Fin (m+2) →₀ ℝ => a.sum (fun _ r => r)) hw
  simpa [Finsupp.sum_mapDomain_index] using e

private lemma small {k : ℕ} (h : k < n) (f : ⦋k⦌ ⟶ ⦋n⦌) :
    ¬ Function.Surjective f := by
  intro hs
  have hh : n+1 ≤ k+1 := by simpa using Fintype.card_le_of_surjective _ hs
  omega

private lemma missing {k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f)
    (t : StdSimplex ℝ (Fin (k+1))) : ¬ ∀ i, 0 < (StdSimplex.map f t).weights i := by
  intro h
  apply hf
  intro i
  exact Finsupp.mem_range_of_mapDomain_ne_zero (ne_of_gt (h i))

private lemma center (k : ℕ) : ∃ v : Fin k → I, v ∉ Cube.boundary _ := by
  refine ⟨fun _ => ⟨1/2,by constructor <;> norm_num⟩,?_⟩
  rintro ⟨i,hi|hi⟩ <;> have he := congrArg Subtype.val hi <;> norm_num at he

private lemma cells (Y : BasedSpace.{u}) (x : K _⦋m+1⦌)
    (e : SSet.toTop.obj K ⟶ Y.space)
    (gen : ∀ (d : SimplexCategoryᵒᵖ) (y : K.obj d), ∃ f : d.unop ⟶ ⦋m+1⦌, K.map f.op x = y)
    (sep : ∀ (d : SimplexCategoryᵒᵖ) (y z : K.obj d),
        (∀ t, e (atSimplex K d y t) = e (atSimplex K d z t)) → y = z)
    (bd : ∀ t : StdSimplex ℝ (Fin (m+2)), (¬ ∀ i, 0 < t.weights i) → e (atSimplex K _ x t) = Y.point) :
    ∃ p : pt ⟶ K, e (realization K p).point = Y.point ∧
      (∀ k, k < m+1 → ∀ y : K _⦋k⦌, y = star p _) ∧
      (∀ y : K _⦋m+1⦌, y = star p _ ∨ y = x) := by
  have hf (k : ℕ) (f : ⦋k⦌ ⟶ ⦋m+1⦌) (hn : ¬ Function.Surjective f)
      (t : StdSimplex ℝ (Fin (k+1))) :
      e (atSimplex K _ (K.map f.op x) t) = Y.point := by
    rw [simplex_map]
    exact bd _ (missing f hn t)
  let q := SimplexCategory.const ⦋0⦌ ⦋m+1⦌ 0
  let p : pt ⟶ K := SSet.yonedaEquiv.symm (K.map q.op x)
  have hp : e (realization K p).point = Y.point := by
    change e (atSimplex K _ (SSet.yonedaEquiv p) _) = _
    unfold p
    rw [Equiv.apply_symm_apply]
    exact hf 0 q (small (Nat.succ_pos _) q) _
  have hstar (k : ℕ) (f : ⦋k⦌ ⟶ ⦋m+1⦌) (hn : ¬ Function.Surjective f) :
      K.map f.op x = star p _ := by
    apply sep
    intro t
    rw [simplex_star, hp]
    exact hf k f hn t
  refine ⟨p,hp,?_,?_⟩
  · intro k hk y
    obtain ⟨f,rfl⟩ := gen _ y
    exact hstar k f (small hk f)
  · intro y
    obtain ⟨f,rfl⟩ := gen _ y
    by_cases h : Function.Surjective f
    · right
      have : Epi f := epi_iff_surjective.mpr h
      rw [eq_id_of_epi f,op_id,K.map_id]
      rfl
    · exact .inl (hstar _ f h)

private lemma boundary_chart (x : K _⦋m+1⦌) (p : pt ⟶ K)
    (low : ∀ y : K _⦋m⦌, y = star p _) (t : StdSimplex ℝ (Fin (m+2)))
    (ht : ¬ ∀ i, 0 < t.weights i) :
    atSimplex K _ x t = (realization K p).point := by
  obtain ⟨i,r,rfl⟩ := face_rep t ht
  exact (simplex_map (δ i).op x r).symm.trans (by rw [low (K.map (δ i).op x), simplex_star])

private lemma identify {Y : BasedSpace.{u}} [T2Space Y] (p : pt ⟶ K)
    (e : SSet.toTop.obj K ⟶ Y.space)
    (hp : e (realization K p).point = Y.point)
    (q : (Fin n → I) → SSet.toTop.obj K) (hq : Continuous q) (hq' : Function.Surjective q)
    (hb : ∀ v ∈ Cube.boundary _, q v = (realization K p).point)
    (a : CubicalLoop n Y) (he : ∀ v, e (q v) = a v)
    (hi : ∀ v, v ∉ Cube.boundary _ → a v ≠ Y.point ∧ ∀ w, a v = a w → v = w)
    (hs : ∀ y, y ≠ Y.point → ∃ v, a v = y) :
    ∃ h : realization K p ≃ₜ Y, h (realization K p).point = Y.point ∧
      ∀ v, h (q v) = a v := by
  have bij : Function.Bijective e := by
    constructor
    · intro x y h
      obtain ⟨v,rfl⟩ := hq' x
      obtain ⟨w,rfl⟩ := hq' y
      rw [he,he] at h
      by_cases hv : v ∈ Cube.boundary _
      · have hw : w ∈ Cube.boundary _ := by
          by_contra hn
          exact (hi w hn).1 (h.symm.trans (GenLoop.boundary a v hv))
        rw [hb v hv,hb w hw]
      exact congrArg q ((hi v hv).2 w h)
    · intro y
      by_cases hy : y = Y.point
      · exact ⟨_,hp.trans hy.symm⟩
      obtain ⟨v,hv⟩ := hs y hy
      exact ⟨q v,(he v).trans hv⟩
  have : CompactSpace (realization K p) := ⟨by
    have h := isCompact_univ.image hq
    rw [Set.image_univ,hq'.range_eq] at h
    exact h⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e bij)
    e.hom.continuous,hp,he⟩

/-- The singular simplex parametrized by the suspended cube generates the
simplicial quotient. Its characteristic map realizes the prescribed orientation. -/
theorem model : modelType.{u} := by
  intro s hs a ha step m c hc
  let Y := S.{u} (m+1)
  let g : C(StdSimplex ℝ (Fin (m+2)), Y) := (a (m+1)).val.comp ⟨c.symm,c.symm.continuous⟩
  obtain ⟨X,x,e,ev,gen,sep⟩ := generate (n := m+1) Y.space g
  have eval (v : Fin (m+1) → I) : e (atSimplex X _ x (c v)) = a (m+1) v := by
    rw [ev]
    change a (m+1) (c.symm (c v)) = _
    rw [c.symm_apply_apply]
  have bd (t : StdSimplex ℝ (Fin (m+2))) (h : ¬ ∀ i, 0 < t.weights i) :
      e (atSimplex X _ x t) = Y.point := by
    obtain ⟨v,rfl⟩ := c.surjective t
    exact (eval v).trans (GenLoop.boundary _ _ ((hc v).mp h))
  obtain ⟨p,hp,low,top⟩ := cells Y x e gen sep bd
  have hi := cube_interior s hs a ha step (m+1)
  refine ⟨X,p,x,?_,fun i => low m (Nat.lt_succ_self _) _,low,top,deg x gen,?_⟩
  · intro h
    obtain ⟨v,hv⟩ := center (m+1)
    apply (hi v hv).1
    rw [← eval v,h,simplex_star]
    exact hp
  · have : T2Space Y := inferInstanceAs (T2Space (ULift.{u} (J 0 (m+1))))
    exact identify (Y := Y) p e hp (fun v => atSimplex X _ x (c v))
      ((atSimplex X _ x).continuous.comp c.continuous)
      ((onto x gen).comp c.surjective)
      (fun v hv => boundary_chart x p (low m (Nat.lt_succ_self _)) _ ((hc v).mpr hv))
      (a (m+1)) eval hi (covers s hs a ha step (m+1))

end IndexGeometry.TOP05.OrientedSphereModel
