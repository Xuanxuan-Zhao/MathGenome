import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SingularMoore
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.SingularMoore
universe u
set_option backward.isDefEq.respectTransparency false
abbrev NatCh := ChainComplex Mod.{u} ℕ

section
variable (X : SM.{u})
def forgetN (n : ℕ) : (M.obj X).X n ⟶ X.obj (op ⦋n⦌) := (objX X n).arrow

lemma forgetN_inj (n : ℕ) : Function.Injective (forgetN X n) :=
  (ModuleCat.mono_iff_injective (objX X n).arrow).mp inferInstance

lemma face_zero (n : ℕ) (i : Fin (n+1)) (z : (M.obj X).X (n+1)) :
    X.δ i.succ (forgetN X (n+1) z) = 0 := by
  suffices h : (objX X (n+1)).arrow ≫ X.δ i.succ = 0 from
    ConcreteCategory.congr_hom h z
  rw [objX_add_one, ← Subobject.factorThru_arrow _ _
    (Subobject.finset_inf_arrow_factors Finset.univ _ i (by simp)),Category.assoc,
    kernelSubobject_arrow_comp,comp_zero]

lemma forgetN_d (n : ℕ) (z : (M.obj X).X (n+1)) :
    forgetN X n ((M.obj X).d (n+1) n z) =
      X.δ (0 : Fin (n+2)) (forgetN X (n+1) z) := by
  suffices h : (M.obj X).d (n+1) n ≫ forgetN X n =
      forgetN X (n+1) ≫ X.δ (0 : Fin (n+2)) from ConcreteCategory.congr_hom h z
  unfold M forgetN
  rw [normalizedMooreComplex_objD]
  cases n <;> simp [objD]

def span {A : Mod.{u}} (x : A) : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ A :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ A x).comp ULift.moduleEquiv.toLinearMap)

lemma normalized_preimage (n : ℕ) (x : X.obj (op ⦋n⦌))
    (h : (objX X n).Factors (span x)) :
    ∃ z, forgetN X n z = x := by
  refine ⟨(Subobject.factorThru _ _ h) (ULift.up 1),?_⟩
  change ((Subobject.factorThru _ _ h ≫ (objX X n).arrow) (ULift.up 1)) = x
  rw [Subobject.factorThru_arrow]
  simp [span]

lemma boundary_iff (C : NatCh.{u}) (n : ℕ) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔ ∃ c : C.X (n+1), C.d (n+1) n c = C.iCycles n z := by
  rw [← (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance |>.eq_iff,
    map_zero,← ConcreteCategory.comp_apply,C.homology_π_ι,ConcreteCategory.comp_apply]
  have hp : (ComplexShape.down ℕ).prev n = n+1 :=
    (ComplexShape.down ℕ).prev_eq' (by simp [ComplexShape.down_Rel])
  have h : C.pOpcycles n (C.iCycles n z) = 0 ↔ ∃ c : C.X ((ComplexShape.down ℕ).prev n),
      C.d ((ComplexShape.down ℕ).prev n) n c = C.iCycles n z :=
    (C.sc n).moduleCat_pOpcycles_eq_zero_iff _
  rw [hp] at h
  exact h

lemma cycle_exists (C : NatCh.{u}) (n : ℕ) (x : C.X n)
    (h : ∀ j, (ComplexShape.down ℕ).Rel n j → C.d n j x = 0) :
    ∃ z, C.iCycles n z = x := by
  let S := C.sc n
  have hx : S.g x = 0 := by
    change C.d n _ x = 0
    by_cases hr : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
    · exact h _ hr
    rw [C.shape _ _ hr]; rfl
  let a : S.g.hom.ker := ⟨x,hx⟩
  exact ⟨S.moduleCatCyclesIso.inv a,ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles a⟩

lemma positive (n : ℕ) (x : X.obj (op ⦋n+1⦌))
    (h : ∀ i : Fin (n+1), X.δ i.succ x = 0) :
    ∃ z, forgetN X (n+1) z = x := by
  apply normalized_preimage
  rw [objX_add_one]
  refine (Subobject.finset_inf_factors _).mpr fun i _ => kernelSubobject_factors _ _ ?_
  apply ConcreteCategory.hom_ext
  intro a
  simp [span,h]
end
open P202.Cellular P202Specs.SingularChains Convexity
local instance (n : ℕ) : T2Space (StandardSimplex n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
open KTheoryFoundations.Topology.RelativeSimplexBoundary
open scoped unitInterval
open private prepend prependMap prepend_surjective
  prepend_zero_weight prepend_succ_weight prepend_eq_face_zero face_weight_missing
  simplex_zero_eq_vertex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
section
variable {n : ℕ}

lemma on_face (x : StandardSimplex (n+1)) (i : Fin (n+2)) (h : x.weights i = 0) :
    ∃ t, faceInclusion i t = x := by
  let w := Finsupp.comapDomain i.succAbove x.weights Fin.succAbove_right_injective.injOn
  have hw : Finsupp.mapDomain i.succAbove w = x.weights := by
    refine Finsupp.mapDomain_comapDomain _ Fin.succAbove_right_injective _ ?_
    intro j hj
    rw [Fin.range_succAbove]
    exact fun e => (Finsupp.mem_support_iff.mp hj) (by rw [show j = i from e,h])
  refine ⟨⟨w,fun j => x.weights_nonneg _,?_⟩,StdSimplex.ext hw⟩
  have e := congrArg (fun a : Fin (n+2) →₀ ℝ => a.sum (fun _ r => r)) hw
  simpa [Finsupp.sum_mapDomain_index] using e

lemma face_boundary (i : Fin (n+2)) (x : StandardSimplex n) :
    faceInclusion i x ∉ standardSimplexInterior (n+1) :=
  fun h => (ne_of_gt (h i)) (face_weight_missing i x)

lemma missing (x : StandardSimplex n) (hx : x ∉ standardSimplexInterior n) :
    ∃ i, x.weights i = 0 := by
  change ¬ ∀ i, 0 < x.weights i at hx
  obtain ⟨i,h⟩ := not_forall.mp hx
  exact ⟨i,le_antisymm (le_of_not_gt h) (x.weights_nonneg _)⟩

def cone (n : ℕ) := prependMap n
lemma cone_base (x : StandardSimplex n) : cone n (0,x) = faceInclusion 0 x :=
  prepend_eq_face_zero x

lemma cone_side (t : I) (x : StandardSimplex n) (h : t = 1 ∨ x ∉ standardSimplexInterior n) :
    ∃ (i : Fin (n+1)) (z : StandardSimplex n), faceInclusion i.succ z = cone n (t,x) := by
  rcases h with rfl|hx
  · refine ⟨0,on_face _ _ ?_⟩
    change (prepend 1 x).weights _ = _
    rw [prepend_succ_weight]; simp
  · obtain ⟨i,hi⟩ := missing x hx
    refine ⟨i,on_face _ _ ?_⟩
    change (prepend t x).weights _ = _
    rw [prepend_succ_weight,hi,mul_zero]

lemma descend {Y : Type*} [TopologicalSpace Y] (g : I × StandardSimplex n → Y)
    (hg : Continuous g) (ht : ∀ x y, g (1,x) = g (1,y)) :
    ∃ f : C(StandardSimplex (n+1),Y), ∀ t x, f (cone n (t,x)) = g (t,x) := by
  have hs : Function.Surjective (cone n) := prepend_surjective n
  let f := fun x => g (hs x).choose
  have he : f ∘ cone n = g := by
    funext p
    obtain ⟨s,y⟩ := p
    suffices H : ∀ q, cone n q = cone n (s,y) → g q = g (s,y) from H _ (hs _).choose_spec
    rintro ⟨t,x⟩ h
    change prepend t x = prepend s y at h
    have e : t = s := by
      apply Subtype.ext
      simpa only [prepend_zero_weight] using congrArg (fun z => z.weights 0) h
    subst s
    by_cases ht' : t = 1
    · subst t; exact ht x y
    have hn : 1 - (t : ℝ) ≠ 0 := fun h => ht' (Subtype.ext (sub_eq_zero.mp h).symm)
    have ex : x = y := by
      ext i
      have hi := congrArg (fun z => z.weights i.succ) h
      simp only [prepend_succ_weight] at hi
      exact mul_left_cancel₀ hn hi
    rw [ex]
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs (cone n).continuous
  exact ⟨⟨f,hq.continuous_iff.mpr (he.symm ▸ hg : Continuous (f ∘ cone n))⟩,
    fun t x => congrFun he (t,x)⟩

lemma cone_reverse (i : Fin (n+1)) (x : StandardSimplex n) :
    ∃ t y, cone n (t,y) = faceInclusion i.succ x ∧
      (t = 1 ∨ y ∉ standardSimplexInterior n) := by
  obtain ⟨⟨t,y⟩,h⟩ := prepend_surjective n (faceInclusion i.succ x)
  refine ⟨t,y,h,?_⟩
  change prepend t y = _ at h
  have e := face_weight_missing i.succ x
  rw [← h,prepend_succ_weight] at e
  rcases mul_eq_zero.mp e with ht|hy
  · exact Or.inl (Subtype.ext (sub_eq_zero.mp ht).symm)
  · exact Or.inr fun hi => (hi i).ne' hy
end

variable {Y : Type u} [TopologicalSpace Y] [AddCommGroup Y] {V : SM.{u}}
  (E : Model Y V) {n : ℕ}

def rep (z : (M.obj V).cycles n) :=
  E.ev n (forgetN V n ((M.obj V).iCycles n z))

lemma rep_boundary (z : (M.obj V).cycles n) (x : StandardSimplex n)
    (hx : x ∉ standardSimplexInterior n) : rep E z x = 0 := by
  obtain ⟨i,hi⟩ := missing x hx
  cases n with
  | zero =>
    have hi0 : i = 0 := Fin.ext (by omega)
    rw [hi0,simplex_zero_eq_vertex x] at hi
    simp at hi
  | succ n =>
    obtain ⟨t,rfl⟩ := on_face x i hi
    unfold rep
    rw [← E.face]
    suffices h : V.δ i (forgetN V (n+1) ((M.obj V).iCycles (n+1) z)) = 0 by
      rw [h,E.zero]
    cases i using Fin.cases with
    | zero =>
      have hz : (M.obj V).d (n+1) n ((M.obj V).iCycles (n+1) z) = 0 :=
        ConcreteCategory.congr_hom ((M.obj V).iCycles_d _ _) z
      rw [← forgetN_d,hz,map_zero]
    | succ i => exact face_zero V n i _

lemma cycle_of_map (f : C(StandardSimplex n,Y))
    (hf : ∀ x, x ∉ standardSimplexInterior n → f x = 0) :
    ∃ z : (M.obj V).cycles n, rep E z = f := by
  obtain ⟨x,rfl⟩ := (E.ev n).surjective f
  suffices h : ∃ z, forgetN V n ((M.obj V).iCycles n z) = x by
    obtain ⟨z,hz⟩ := h
    exact ⟨z,congrArg (E.ev n) hz⟩
  cases n with
  | zero =>
    obtain ⟨w,hw⟩ := normalized_preimage V 0 x (Subobject.top_factors _)
    obtain ⟨z,hz⟩ := cycle_exists (M.obj V) 0 w (by
      intro j hj
      change j+1 = 0 at hj
      contradiction)
    exact ⟨z,by rw [hz,hw]⟩
  | succ n =>
    have h : ∀ i : Fin (n+2), V.δ i x = 0 := by
      intro i
      apply (E.ev n).injective
      ext t
      rw [E.face,E.zero,hf _ (face_boundary i t)]
    obtain ⟨w,hw⟩ := positive V n x (fun i => h i.succ)
    obtain ⟨z,hz⟩ := cycle_exists (M.obj V) (n+1) w (by
      intro j hj
      change j+1 = n+1 at hj
      obtain rfl := Nat.succ.inj hj
      apply forgetN_inj
      rw [forgetN_d,hw,h,map_zero])
    exact ⟨z,by rw [hz,hw]⟩

/-- A cycle bounds precisely when its simplex contracts relative to the boundary. -/
lemma contracts (z : (M.obj V).cycles n) :
    (M.obj V).homologyπ n z = 0 ↔
    ∃ g : I × StandardSimplex n → Y, Continuous g ∧
      (∀ x, g (0,x) = rep E z x) ∧
      ∀ t x, t = 1 ∨ x ∉ standardSimplexInterior n → g (t,x) = 0 := by
  rw [boundary_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨E.ev (n+1) (forgetN V (n+1) w) ∘ cone n,
      (E.ev _ _).continuous.comp (cone n).continuous,?_,?_⟩
    · intro x
      rw [Function.comp_apply,cone_base,← E.face,← forgetN_d,hw]
      rfl
    · intro t x h
      obtain ⟨i,y,hy⟩ := cone_side t x h
      rw [Function.comp_apply,← hy,← E.face,face_zero,E.zero]
  · rintro ⟨g,hg,h0,hs⟩
    obtain ⟨f,hf⟩ := descend g hg (fun x y => by rw [hs 1 x (.inl rfl),hs 1 y (.inl rfl)])
    obtain ⟨a,rfl⟩ := (E.ev (n+1)).surjective f
    have ha : ∀ i : Fin (n+1), V.δ i.succ a = 0 := by
      intro i
      apply (E.ev n).injective
      ext x
      obtain ⟨t,y,he,hy⟩ := cone_reverse i x
      rw [E.face,E.zero,← he,hf,hs _ _ hy]
    obtain ⟨w,hw⟩ := positive V n a ha
    refine ⟨w,forgetN_inj V n ?_⟩
    rw [forgetN_d,hw]
    apply (E.ev n).injective
    ext x
    rw [E.face,← cone_base,hf,h0]
    rfl

lemma rep_sub (z w : (M.obj V).cycles n) (x : StandardSimplex n) :
    rep E (z-w) x = rep E z x - rep E w x := by
  apply eq_sub_iff_add_eq.mpr
  unfold rep
  rw [← E.add,← map_add,← map_add,sub_add_cancel]

include E in
lemma add_small {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (f g : D → Y) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => f t + g t) := by
  let K := CompHaus.of (ULift.{u} D)
  exact (E.add_cont K (fun t => f t.down) (fun t => g t.down)
    (hf.comp continuous_uliftDown) (hg.comp continuous_uliftDown)).comp continuous_uliftUp

variable (c : (Fin n → I) ≃ₜ StandardSimplex n)
  (hc : ∀ t, c t ∉ standardSimplexInterior n ↔ t ∈ Cube.boundary (Fin n))

def loopOf (z : (M.obj V).cycles n) : Loop Y n :=
  ⟨(rep E z).comp ⟨c,c.continuous⟩, fun t ht => rep_boundary E z _ ((hc t).mpr ht)⟩

lemma loopOf_apply (z : (M.obj V).cycles n) (t) :
    loopOf E c hc z t = rep E z (c t) := rfl

lemma loop_surj : Function.Surjective (loopOf E c hc) := by
  intro a
  obtain ⟨z,hz⟩ := cycle_of_map E (a.val.comp ⟨c.symm,c.symm.continuous⟩) (by
    intro x hx
    apply GenLoop.boundary a
    exact (hc _).mp (by simpa using hx))
  refine ⟨z, GenLoop.ext _ _ fun t => ?_⟩
  rw [loopOf_apply,hz]
  change a (c.symm (c t)) = _
  rw [c.symm_apply_apply]

variable [ContinuousNeg Y]

lemma same_class (z w : (M.obj V).cycles n) :
    GenLoop.Homotopic (loopOf E c hc z) (loopOf E c hc w) ↔
      (M.obj V).homologyπ n z = (M.obj V).homologyπ n w := by
  rw [← sub_eq_zero,← map_sub,contracts E]
  constructor
  · rintro ⟨H⟩
    let p : I × StandardSimplex n → I × (Fin n → I) := fun q => (q.1,c.symm q.2)
    have hp : Continuous p := continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)
    refine ⟨fun q => H (p q) - rep E w q.2,?_,?_,?_⟩
    · simp only [sub_eq_add_neg]
      exact add_small E _ _ (H.continuous.comp hp)
        (((rep E w).continuous.comp continuous_snd).neg)
    · intro x
      change H (0,c.symm x) - _ = _
      rw [H.apply_zero,GenLoop.coe_coe,loopOf_apply,c.apply_symm_apply,rep_sub]
    · intro t x h
      change H (t,c.symm x) - rep E w x = _
      rcases h with rfl|hx
      · rw [H.apply_one,GenLoop.coe_coe,loopOf_apply,c.apply_symm_apply,sub_self]
      · have hx' := (hc (c.symm x)).mp (by rwa [c.apply_symm_apply])
        rw [H.eq_snd _ hx',GenLoop.coe_coe,loopOf_apply,c.apply_symm_apply,sub_self]
  · rintro ⟨g,hg,h0,hs⟩
    refine ⟨⟨⟨⟨fun q => g (q.1,c q.2) + rep E w (c q.2),?_⟩,?_,?_⟩,?_⟩⟩
    · exact add_small E _ _ (hg.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd)))
        ((rep E w).continuous.comp (c.continuous.comp continuous_snd))
    · intro t
      change g (0,c t) + rep E w (c t) = rep E z (c t)
      rw [h0,rep_sub,sub_add_cancel]
    · intro t
      change g (1,c t) + rep E w (c t) = rep E w (c t)
      rw [hs _ _ (.inl rfl),zero_add]
    · intro s t ht
      change g (s,c t) + rep E w (c t) = rep E z (c t)
      have h := (hc t).mpr ht
      rw [hs _ _ (.inr h),rep_boundary E w _ h,rep_boundary E z _ h,zero_add]

private lemma quotient_equiv {A B D : Type*} (f : A → B) (g : A → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : B ≃ D, ∀ x, e (f x) = g x := by
  let k : B → D := fun b => g (hf b).choose
  have hk (x : A) : k (f x) = g x := (h _ _).mp (hf _).choose_spec
  have hb : Function.Bijective k := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := hf a
      obtain ⟨y,rfl⟩ := hf b
      rw [hk,hk]
      exact (h x y).mpr
    · intro d
      obtain ⟨x,rfl⟩ := hg d
      exact ⟨f x,hk x⟩
  exact ⟨Equiv.ofBijective k hb,hk⟩

theorem comparison : comparisonType.{u} := by
  intro Y _ _ _ V E n c hc
  let f : (M.obj V).cycles n → Spaces.pi n (based Y 0) := fun z => ⟦loopOf E c hc z⟧
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a,rfl⟩ := Quotient.exists_rep b
    obtain ⟨z,rfl⟩ := loop_surj E c hc a
    exact ⟨z,rfl⟩
  obtain ⟨e,he⟩ := quotient_equiv f ((M.obj V).homologyπ n) hf
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    (fun x y => Quotient.eq.trans (same_class E c hc x y))
  refine ⟨e,?_,?_⟩
  · intro a b d hd
    obtain ⟨x,rfl⟩ := loop_surj E c hc a
    obtain ⟨y,rfl⟩ := loop_surj E c hc b
    have h : d = loopOf E c hc (x+y) := by
      apply GenLoop.ext
      intro t
      rw [hd,loopOf_apply,loopOf_apply,loopOf_apply]
      unfold rep
      rw [map_add,map_add,E.add]
    rw [h]
    change e (f (x+y)) = e (f x) + e (f y)
    rw [he,he,he,map_add]
  · intro z a ha
    have h : a = loopOf E c hc z := GenLoop.ext _ _ ha
    rw [h]
    exact he z

end IndexGeometry.TOP05.SingularMoore
