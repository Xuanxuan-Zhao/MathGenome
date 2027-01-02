import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedLinearDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothBoundaryOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import Mathlib.LinearAlgebra.Matrix.Swap
noncomputable section
namespace IndexGeometry.TOP08.MarkedLinearDegree
open Matrix CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.PrismHomotopy unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {n : ℕ}
lemma act_mul (A B : Square n) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    act (A * B) (by rw [det_mul]; exact mul_ne_zero ha hb) = act B hb ≫ act A ha := by
  unfold act
  rw [← Functor.map_comp]
  congr 1
  apply PairMap.ext
  ext v : 1
  exact (mulVec_mulVec v A B).symm

lemma act_one : act (1 : Square n) (by simp) = 𝟙 _ := by
  unfold act
  rw [show linearPair (1 : Square n) _ = 𝟙 _ from PairMap.ext _ _ (by
    ext v : 1
    exact one_mulVec v),CategoryTheory.Functor.map_id]

lemma act_path {A B : Square n} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (p : I → Square n) (hp : Continuous p) (h0 : p 0 = A) (h1 : p 1 = B)
    (hn : ∀ t, (p t).det ≠ 0) : act A ha = act B hb := by
  let H : PairHomotopy (linearPair A ha) (linearPair B hb) := {
    homotopy := {
      toFun := fun z => p z.1 *ᵥ z.2
      continuous_toFun := (hp.comp continuous_fst).matrix_mulVec continuous_snd
      map_zero_left := fun v => congrArg (fun m : Square n => m *ᵥ v) h0
      map_one_left := fun v => congrArg (fun m : Square n => m *ᵥ v) h1 }
    preserves := fun t v => mulVec_nonzero (hn t) v.property }
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ H (n : ℤ)).1


def Correct (A : Square n) : Prop :=
  ∀ h : A.det ≠ 0, act A h = if 0 < A.det then 𝟙 _ else -𝟙 _

lemma correct_mul {A B : Square n} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (a : Correct A) (b : Correct B) : Correct (A * B) := by
  intro h
  rw [act_mul A B ha hb,b hb,a ha,det_mul]
  rcases lt_or_gt_of_ne ha with hA|hA <;> rcases lt_or_gt_of_ne hb with hB|hB
  · simp [hA.not_gt,hB.not_gt,mul_pos_of_neg_of_neg hA hB]
  · simp [hA.not_gt,hB,(mul_neg_of_neg_of_pos hA hB).not_gt]
  · simp [hA,hB.not_gt,(mul_neg_of_pos_of_neg hA hB).not_gt]
  · simp [hA,hB,mul_pos hA hB]

lemma correct_transvection (t : TransvectionStruct (Fin n) ℝ) : Correct t.toMatrix := by
  intro h
  rw [ite_eq_left (by simp),← act_one]
  refine act_path h _ (fun s => transvection t.i t.j ((1-s.val)*t.c)) ?_ ?_ ?_ ?_
  · apply continuous_matrix
    intro i j
    simp only [transvection,Matrix.add_apply,single_apply]
    split <;> fun_prop
  · simp [TransvectionStruct.toMatrix]
  · simp
  · intro s
    simp [det_transvection_of_ne _ _ t.hij]

lemma correct_positive (D : Fin n → ℝ) (hd : ∀ i, 0 < D i) : Correct (diagonal D) := by
  intro h
  have hd' : 0 < (diagonal D).det := by
    rw [det_diagonal]
    exact Finset.prod_pos fun i _ => hd i
  rw [ite_eq_left hd',← act_one]
  refine act_path h _ (fun s => diagonal (fun i => (1-s.val)*D i + s.val)) ?_ ?_ ?_ ?_
  · apply continuous_matrix
    intro i j
    simp only [diagonal_apply]
    split <;> fun_prop
  · simp
  · simp
  · intro s
    rw [det_diagonal]
    apply ne_of_gt
    apply Finset.prod_pos
    intro i _
    rcases s.property.2.eq_or_lt with hs|hs
    · simp [hs]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs) (hd i)) s.property.1

def flipAxis (i : Fin n) : Square n := diagonal fun j => if j = i then -1 else 1

lemma det_flipAxis (i : Fin n) : (flipAxis i).det = -1 := by
  simp [flipAxis,det_diagonal]

lemma correct_diagonal (D : Fin n → ℝ) (hd : (diagonal D).det ≠ 0)
    (hr : ∀ i : Fin n, Correct (flipAxis i)) : Correct (diagonal D) := by
  classical
  suffices ∀ s : Finset (Fin n), ∀ d : Fin n → ℝ, (diagonal d).det ≠ 0 →
      (∀ i ∉ s, 0 < d i) → Correct (diagonal d) from this .univ D hd (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun d _ h => correct_positive d fun i => h i (by simp)
  | @insert i s hi ih =>
    intro d hn h
    have hne : d i ≠ 0 := by
      rw [det_diagonal] at hn
      exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))
    rcases lt_or_gt_of_ne hne with hl|hl
    · let e (j) := if j = i then -d j else d j
      have he : diagonal d = flipAxis i * diagonal e := by
        rw [flipAxis,diagonal_mul_diagonal]
        congr 1
        ext j
        by_cases hj : j = i <;> simp [e,hj]
      rw [he] at hn ⊢
      rw [det_mul] at hn
      have hn' := right_ne_zero_of_mul hn
      apply correct_mul (left_ne_zero_of_mul hn) hn' (hr i) (ih e hn' ?_)
      intro j hj
      by_cases hji : j = i
      · simp [e,hji,hl]
      · simpa [e,hji] using h j (by simp [hj,hji])
    · apply ih d hn
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hl
      exact h j (by simp [hj,hji])
end IndexGeometry.TOP08.MarkedLinearDegree
noncomputable section
namespace IndexGeometry.TOP08.Marking.Local
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation CategoryTheory unitInterval Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {n : ℕ}

/-- Puncture at an arbitrary interior point, including in dimension zero. -/
abbrev Punct (p : simplex n) := {x : simplex n // x ≠ p}
def InteriorPoint (p : simplex n) := ∀ i, 0 < p.weights i
variable {p : simplex n}

def ratio (p x : simplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => x.weights i / p.weights i

lemma ratio_le (hp : InteriorPoint p) (x : simplex n) (i) :
    ratio p x * p.weights i ≤ x.weights i :=
  (le_div_iff₀ (hp i)).mp (Finset.inf'_le _ (Finset.mem_univ i))

lemma ratio_nn (hp : InteriorPoint p) (x : simplex n) : 0 ≤ ratio p x :=
  Finset.le_inf' _ _ (fun i _ => div_nonneg (x.weights_nonneg i) (hp i).le)

lemma ratio_lt (hp : InteriorPoint p) (x : Punct p) : ratio p x.val < 1 := by
  by_contra! h
  have hl (i) : p.weights i ≤ x.val.weights i :=
    (le_mul_of_one_le_left (hp i).le h).trans (ratio_le hp _ i)
  apply x.property
  apply Convexity.StdSimplex.ext
  ext i
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hl i)).mp
    (by rw [p.total_of_fintype,x.val.total_of_fintype]) i (Finset.mem_univ i)).symm

def scale (t : I) (x : Punct p) : ℝ := (1-t.val) * ratio p x.val

lemma scale_le (hp : InteriorPoint p) (t : I) (x : Punct p) :
    scale t x ≤ ratio p x.val :=
  mul_le_of_le_one_left (ratio_nn hp _) (sub_le_self _ t.property.1)

lemma den_pos (hp : InteriorPoint p) (t : I) (x : Punct p) :
    0 < 1 - scale t x := sub_pos.mpr ((scale_le hp t x).trans_lt (ratio_lt hp x))

def slide (hp : InteriorPoint p) (t : I) (x : Punct p) : simplex n where
  weights := Finsupp.equivFunOnFinite.symm fun i =>
    (x.val.weights i - scale t x * p.weights i) / (1 - scale t x)
  nonneg := by
    intro i
    exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
      (scale_le hp t x) (hp i).le).trans (ratio_le hp _ i))) (den_pos hp t x).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i, (x.val.weights i - scale t x * p.weights i) / (1 - scale t x) = 1
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
      p.total_of_fintype,x.val.total_of_fintype,mul_one,div_self (den_pos hp t x).ne']

lemma slide_ne (hp : InteriorPoint p) (t : I) (x : Punct p) : slide hp t x ≠ p := by
  intro h
  apply x.property
  apply Convexity.StdSimplex.ext
  ext i
  have hh := congrArg (fun z : simplex n => z.weights i) h
  change (x.val.weights i - scale t x * p.weights i) / (1 - scale t x) = p.weights i at hh
  rw [div_eq_iff (den_pos hp t x).ne'] at hh
  linarith

lemma slide_cont (hp : InteriorPoint p) : Continuous (fun z : I × Punct p => slide hp z.1 z.2) := by
  have c (i) : Continuous (fun z : I × Punct p => z.2.val.weights i) :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
      (continuous_subtype_val.comp continuous_snd)
  have cr : Continuous (fun z : I × Punct p => ratio p z.2.val) :=
    Continuous.finset_inf'_apply _ (fun i _ => (c i).div_const _)
  have cs : Continuous (fun z : I × Punct p => scale z.1 z.2) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul cr
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff.mpr
  apply continuous_pi
  intro i
  exact ((c i).sub (cs.mul continuous_const)).div (continuous_const.sub cs)
    (fun z => (den_pos hp z.1 z.2).ne')

lemma slide_face (hp : InteriorPoint p) (x : Punct p) :
    slide hp 0 x ∈ (simplexPair n).subspace := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => x.val.weights i / p.weights i)
  change ratio p x.val = x.val.weights i / p.weights i at hi
  refine ⟨i,?_⟩
  change (x.val.weights i - scale 0 x * p.weights i) / (1 - scale 0 x) = 0
  simp [scale,hi,(hp i).ne']
lemma avoid (hp : InteriorPoint p) (x : (simplexPair n).sub) : (x.val : simplex n) ≠ p := by
  obtain ⟨i,hi⟩ := x.property
  intro h
  exact (hp i).ne' ((congrArg (fun z : simplex n => z.weights i) h.symm).trans hi)

def incl (hp : InteriorPoint p) : C((simplexPair n).sub,Punct p) :=
  ⟨fun x => ⟨x.val,avoid hp x⟩, continuous_subtype_val.subtype_mk _⟩

def retract (hp : InteriorPoint p) : C(Punct p,(simplexPair n).sub) :=
  ⟨fun x => ⟨slide hp 0 x,slide_face hp x⟩,
    ((slide_cont hp).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

lemma retract_incl (hp : InteriorPoint p) :
    (retract hp).comp (incl hp) = ContinuousMap.id _ := by
  ext x : 1
  obtain ⟨i,hi⟩ := x.property
  have h : ratio p x.val = 0 := by
    have h' := ratio_le hp x.val i
    rw [hi] at h'
    exact le_antisymm (nonpos_of_mul_nonpos_left h' (hp i)) (ratio_nn hp _)
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  ext k
  change (x.val.weights k - scale 0 (incl hp x) * p.weights k) /
    (1 - scale 0 (incl hp x)) = x.val.weights k
  simp [scale,incl,h]

def punctHom (hp : InteriorPoint p) :
    ContinuousMap.Homotopy ((incl hp).comp (retract hp)) (.id _) where
  toFun z := ⟨slide hp z.1 z.2,slide_ne hp z.1 z.2⟩
  continuous_toFun := (slide_cont hp).subtype_mk _
  map_zero_left _ := rfl
  map_one_left x := by
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext i
    change (x.val.weights i - scale 1 x * p.weights i) / (1 - scale 1 x) = x.val.weights i
    simp [scale]

def puncture (hp : InteriorPoint p) : simplexPair n ⟶ localPair (simplex n) p :=
  ⟨𝟙 _, fun y hy => (incl hp ⟨y,hy⟩).property⟩

theorem puncture_iso (hp : InteriorPoint p) (j : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ j).map (puncture hp)) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso
  · intro k
    change IsIso ((homologyFunctor ℤ ℤ k).map (TopCat.ofHom (incl hp)))
    have h : ContinuousMap.Homotopy ((retract hp).comp (incl hp)) (.id _) := by
      rw [retract_incl]
      exact .refl _
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ
      (TopCat.ofHom (incl hp)) (TopCat.ofHom (retract hp)) h (punctHom hp) k).1
  · intro k
    change IsIso ((homologyFunctor ℤ ℤ k).map (𝟙 (simplex n)))
    infer_instance

open P202.LocalOrientation
variable {X : Type} [TopologicalSpace X] [T2Space X]

def toPoint (q : C(simplex n,X)) (hf : ∀ z, q z = q p → z = p) :
    localPair (simplex n) p ⟶ localPair X (q p) :=
  ⟨TopCat.ofHom q,fun z hz h => hz (hf z h)⟩

lemma toPoint_iso (q : C(simplex n,X)) (hf : ∀ z, q z = q p → z = p)
    {U : Set (simplex n)} {V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hp : p ∈ U) (e : U ≃ₜ V) (he : ∀ u, (e u).val = q u.val) (j : ℕ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (j : ℤ)).map (toPoint q hf)) := by
  let F := relativeHomologyFunctor ℤ ℤ (j : ℤ)
  let a := openSupportInclusion U {p}
  let b := openSupportInclusion V {q p}
  let i := supportedPairIsoOfHomeomorph e (Subtype.val ⁻¹' {p}) (Subtype.val ⁻¹' {q p})
    (by
      intro u
      change u.val = p ↔ (e u).val = q p
      rw [he]
      exact ⟨congrArg q,hf _⟩)
  let : T2Space (simplex n) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  have ha : IsIso (F.map a) :=
    openSupportInclusion_isIso ℤ U hu _ isClosed_singleton (singleton_subset_iff.mpr hp) j
  have hb : IsIso (F.map b) :=
    openSupportInclusion_isIso ℤ V hv _ isClosed_singleton (singleton_subset_iff.mpr
      ((he ⟨p,hp⟩) ▸ (e ⟨p,hp⟩).property)) j
  have hs : a ≫ toPoint q hf = i.hom ≫ b := PairMap.ext _ _ (by ext u; exact (he u).symm)
  have hc : IsIso (F.map a ≫ F.map (toPoint q hf)) := by
    rw [← Functor.map_comp,hs,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map a) _

open SmoothBoundaryOrientation DualCells FlagComparison Structures
open HomologicalComplex P202.LefschetzAbsoluteCohomology
open P202Specs.Topology P202Specs.CellularChains
omit [T2Space X] in
lemma cycle_of_quotient (T : Set X) (x : ZChain X n)
    (hc : (K T).d (n : ℤ) ((n : ℤ)-1) (quotient T n x) = 0) : relCycle T x := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [show ((n.succ : ℕ) : ℤ)-1 = (n : ℤ) by omega] at hc
    have e := congrArg (fun f => f.hom (raw X (n+1) x)) ((π T).comm ((n+1 : ℕ) : ℤ) n)
    change _ = (π T).f (n : ℤ)
      ((ordinaryComplex ℤ ℤ (TopCat.of X)).d ((n+1 : ℕ) : ℤ) n (raw X _ x)) at e
    rw [raw_boundary] at e
    exact (quotient_zero T _).mp (e.symm.trans hc)

omit [T2Space X] in
lemma affine_generator (T : Set X) (f : simplexPair n ⟶ subPair T)
    (hi : IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f)) :
    ∃ hc : relCycle T (pushL f.map.hom n (affineChain ℤ n 1)),
      IsGenerator ℤ (cls T _ hc) := by
  let S := (simplexPair n).subspace
  let z := affineChain ℤ n 1
  obtain ⟨hz,e,he⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ n
  have hc : relCycle (X := simplex n) S z := cycle_of_quotient S z (hz 1)
  have hg : IsGenerator ℤ (cls S z hc) := by
    apply (generator_map_iff ℤ e _).mp
    rw [show e (cls S z hc) = 1 from he 1]
    exact generator_one ℤ
  let g := relativeMap (ordinaryFunctor ℤ ℤ) f
  have h : g.f (n : ℤ) (quotient S n z) = quotient T n (pushL f.map.hom n z) := by
    have h' := congrArg (fun m => (m.f (n : ℤ)).hom (raw (simplex n) n z))
      (projection_map (ordinaryFunctor ℤ ℤ) f)
    exact h'.trans (congrArg ((π T).f (n : ℤ)) (raw_map f.map.hom z))
  have hc' : relCycle T (pushL f.map.hom n z) := by
    apply cycle_of_quotient
    rw [← h]
    have h' := congrArg (fun m => m.hom (quotient S n z)) (g.comm (n : ℤ) ((n : ℤ)-1))
    refine h'.trans ?_
    change (g.f _).hom ((K S).d _ _ (quotient S n z)) = 0
    rw [quotient_cycle S z hc,map_zero]
  refine ⟨hc',?_⟩
  let E := (asIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f)).toLinearEquiv
  suffices E (cls S z hc) = cls T _ hc' by
    rw [← this]
    exact (generator_map_iff ℤ E _).mpr hg
  change homologyMap g (n : ℤ) ((K S).homologyπ _ _) = (K T).homologyπ _ _
  erw [homologyMap_rep]
  apply congrArg ((K T).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K T).iCycles (n : ℤ))).mp inferInstance
  erw [cyclesMap_rep,cyc_eq,cyc_eq]
  exact h

def ordered (q : C(simplex n,X)) := (simplexEquiv (TopCat.of X) n).symm q

lemma chart_generator (hp : InteriorPoint p) (q : C(simplex n,X))
    (hf : ∀ z, q z = q p → z = p)
    {U : Set (simplex n)} {V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hU : p ∈ U) (e : U ≃ₜ V) (he : ∀ u, (e u).val = q u.val) :
    ∃ hc : relCycle ({q p}ᶜ : Set X) (Finsupp.single (ordered q) 1),
      IsGenerator ℤ (cls _ _ hc) := by
  have h₁ := puncture_iso hp (n : ℤ)
  have h₂ := toPoint_iso q hf hu hv hU e he n
  obtain ⟨hc,hg⟩ := affine_generator ({q p}ᶜ : Set X) (puncture hp ≫ toPoint q hf)
    (by rw [Functor.map_comp]; infer_instance)
  have h : pushL (puncture hp ≫ toPoint q hf).map.hom n (affineChain ℤ n 1) =
      Finsupp.single (ordered q) 1 := by
    exact P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom q) n (affineSimplex n) 1
  exact h ▸ (show ∃ hc : relCycle ({q p}ᶜ : Set X)
      (pushL (puncture hp ≫ toPoint q hf).map.hom n (affineChain ℤ n 1)),
      IsGenerator ℤ (cls _ _ hc) from ⟨hc,hg⟩)

omit [T2Space X] in
lemma as_cycle {T : Set X} (c : ZChain X n) (hc : relCycle T c) :
    ∃ a : PDSpec.cycles (X := TopCat.of X) T n, a.val = c := by
  refine ⟨⟨c,?_⟩,rfl⟩
  cases n with
  | zero => trivial
  | succ n => exact (support_iff T (integralD X n c)).mp hc

omit [T2Space X] in
lemma same_class {T : Set X} (c z : PDSpec.cycles (X := TopCat.of X) T n)
    (h : relZero T (c.val-z.val)) : PDSpec.cls c = PDSpec.cls z := by
  apply (Submodule.Quotient.eq _).mpr
  obtain ⟨v,hv⟩ := h
  change supported T (c.val-z.val-integralD X n v) at hv
  rw [support_iff,map_sub,sub_eq_zero] at hv
  refine ⟨LocalSpec.Singular.π (TopCat.of X) T (n+1) v,?_⟩
  exact (congrArg (fun g => ModuleCat.Hom.hom g v)
    ((projection (chainFunctor ℤ ℤ) ⟨TopCat.of X,T⟩).comm (n+1) n)).trans hv.symm

/-- Compare the specified global fundamental chain with the ordered simplex
through an interior point. The coefficient is an integral unit. -/
theorem chart_coefficient (hp : InteriorPoint p) (q : C(simplex n,X))
    (hf : ∀ z, q z = q p → z = p)
    {U : Set (simplex n)} {V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hU : p ∈ U) (e : U ≃ₜ V) (he : ∀ u, (e u).val = q u.val)
    {c : ZChain X n} (hc : fundamental ∅ c) :
    ∃ k : ℤˣ, ∃ a b : PDSpec.cycles (X := TopCat.of X) ({q p}ᶜ) n,
      a.val = c ∧ b.val = Finsupp.single (ordered q) k.val ∧
      PDSpec.cls a = PDSpec.cls b := by
  obtain ⟨hs,hg⟩ := chart_generator hp q hf hu hv hU e he
  have ha := cycle_mono (empty_subset ({q p}ᶜ : Set X)) hc.1
  have hgen := (generator_iff _ c ha).mpr (hc.2 (q p) (by simp))
  obtain ⟨k,hk,_⟩ := generator_change ℤ _ _ hgen hg
  obtain ⟨a,ea⟩ := as_cycle c ha
  obtain ⟨b,eb⟩ := as_cycle _ hs
  refine ⟨k,a,k.val • b,ea,?_,same_class _ _ ?_⟩
  · change k.val • b.val = _
    rw [eb,Finsupp.smul_single,smul_eq_mul,mul_one]
  · change relZero _ (a.val - k.val • b.val)
    rw [ea,eb]
    exact (cls_multiple _ _ _ ha hs k.val).mpr
      (hk.symm.trans (int_smul_eq_zsmul inferInstance k.val (cls _ _ hs)))

open Filter Topology

lemma supported_near {x : X} {z : ZChain X n} (h : supported {x}ᶜ z) :
    ∀ᶠ y in 𝓝 x, supported {y}ᶜ z := by
  unfold supported
  apply (eventually_all_finset z.support).mpr
  intro s hs
  have hclosed : IsClosed (Set.range (DualCells.eval s)) :=
    (isCompact_range (DualCells.eval s).continuous).isClosed
  have hx : x ∈ (Set.range (DualCells.eval s))ᶜ := by
    rintro ⟨t,rfl⟩
    exact h s hs t rfl
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy t ht
  exact hy ⟨t,ht⟩

lemma relZero_near {x : X} {z : ZChain X n} (h : relZero {x}ᶜ z) :
    ∀ᶠ y in 𝓝 x, relZero {y}ᶜ z := by
  obtain ⟨w,hw⟩ := h
  exact (supported_near hw).mono fun _ hy => ⟨w,hy⟩

lemma relCycle_near {x : X} {z : ZChain X n} (h : relCycle {x}ᶜ z) :
    ∀ᶠ y in 𝓝 x, relCycle {y}ᶜ z := by
  cases n with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ n => exact supported_near (z := integralD X n z) h

/-- One signed chain represents the local class throughout a neighborhood. -/
theorem chart_coefficient_near (hp : InteriorPoint p) (q : C(simplex n,X))
    (hf : ∀ z, q z = q p → z = p)
    {U : Set (simplex n)} {V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hU : p ∈ U) (e : U ≃ₜ V) (he : ∀ u, (e u).val = q u.val)
    {c : ZChain X n} (hc : fundamental ∅ c) :
    ∃ k : ℤˣ, ∀ᶠ y in 𝓝 (q p), ∃ a b : PDSpec.cycles (X := TopCat.of X) ({y}ᶜ) n,
      a.val = c ∧ b.val = Finsupp.single (ordered q) k.val ∧
      PDSpec.cls a = PDSpec.cls b := by
  obtain ⟨k,a,b,ha,hb,heq⟩ := chart_coefficient hp q hf hu hv hU e he hc
  refine ⟨k,?_⟩
  filter_upwards [relCycle_near (representative_cycle a), relCycle_near (representative_cycle b),
    relZero_near (representative_difference a b heq)] with y h₁ h₂ h₃
  obtain ⟨u,hu'⟩ := as_cycle _ h₁
  obtain ⟨v,hv'⟩ := as_cycle _ h₂
  exact ⟨u,v,hu'.trans ha,hv'.trans hb,same_class u v (by rw [hu',hv']; exact h₃)⟩

end IndexGeometry.TOP08.Marking.Local
namespace IndexGeometry.TOP08.Marking.Local
open P202Specs.SpheresDisks Set Topology Filter
variable {n : ℕ}
abbrev center (n : ℕ) : simplex n := Convexity.StdSimplex.barycenter

lemma center_weights (i : Fin (n+1)) :
    (center n).weights i = 1 / ((n : ℝ)+1) := by
  simp [center,Convexity.StdSimplex.weights_barycenter_apply]

def coords (r : ℝ) (t : simplex n) (i : Fin n) :=
  r * (t.weights i.succ - 1 / ((n : ℝ)+1))

lemma coords_cont : Continuous (fun z : ℝ × simplex n => coords z.1 z.2) := by
  apply continuous_pi
  intro i
  exact continuous_fst.mul (((Convexity.StdSimplex.continuous_weights_apply ℝ i.succ).comp
    continuous_snd).sub continuous_const)

lemma coords_center (r : ℝ) : coords r (center n) = 0 := by
  ext i
  simp [coords,center_weights]

lemma coords_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (coords (n := n) r) := by
  intro x y h
  have he (i : Fin n) : x.weights i.succ = y.weights i.succ :=
    sub_left_inj.mp (mul_left_cancel₀ hr.ne' (congrFun h i))
  apply Convexity.StdSimplex.ext
  ext i
  cases i using Fin.cases with
  | zero =>
    have hx := x.total_of_fintype
    have hy := y.total_of_fintype
    rw [Fin.sum_univ_succ] at hx hy
    simp only [he] at hx
    exact add_right_cancel (hx.trans hy.symm)
  | succ i => exact he i

lemma coords_nhds {r : ℝ} (hr : 0 < r) :
    range (coords (n := n) r) ∈ 𝓝 0 := by
  let w (v : Fin n → ℝ) (i : Fin n) := v i / r + 1 / ((n : ℝ)+1)
  have hw (i : Fin n) : Continuous (fun v => w v i) :=
    ((continuous_apply i).div_const _).add continuous_const
  have hp : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ∀ i, 0 < w v i := by
    apply eventually_all.mpr
    intro i
    apply (hw i).continuousAt.eventually (lt_mem_nhds _)
    simp [w]
    positivity
  have hs : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ∑ i, w v i < 1 := by
    have hc : Continuous (fun v => ∑ i, w v i) := continuous_finsetSum _ fun i _ => hw i
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simp [w]
    field_simp
    linarith
  filter_upwards [hp,hs] with v hv hs'
  let t : simplex n := {
    weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, w v i) (w v))
    nonneg := by
      intro i
      cases i using Fin.cases with
      | zero => exact sub_nonneg.mpr hs'.le
      | succ i => exact (hv i).le
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ]
      simp }
  refine ⟨t,?_⟩
  ext i
  change r * (w v i - 1 / ((n : ℝ)+1)) = v i
  simp [w]
  field_simp

lemma small_coords {U : Set (Fin n → ℝ)} (hu : IsOpen U) (h0 : 0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : simplex n, coords r t ∈ U := by
  obtain ⟨A,B,hA,_,ha,hb,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_univ (X := simplex n)) (hu.preimage coords_cont) (by
      rintro ⟨r,t⟩ ⟨hr,_⟩
      change r = 0 at hr
      change coords r t ∈ U
      rw [hr,show coords (n := n) 0 t = 0 by ext; simp [coords]]
      exact h0)
  obtain ⟨r,hr,hpos⟩ := Filter.nonempty_of_mem (inter_mem
    (show A ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (hA.mem_nhds (ha rfl))) self_mem_nhdsWithin)
  exact ⟨r,hpos,fun t => h (show (r,t) ∈ A ×ˢ B from ⟨hr,hb (mem_univ t)⟩)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
lemma local_restriction (q : C(simplex n,X)) (hi : Function.Injective q)
    (p : simplex n) (hp : range q ∈ 𝓝 (q p)) :
    ∃ (U : Set (simplex n)) (V : Set X), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ u, (e u).val = q u.val := by
  let U := q ⁻¹' interior (range q)
  have he := (q.continuous.isClosedEmbedding hi).isEmbedding.comp
    (show IsEmbedding (Subtype.val : U → simplex n) from .subtypeVal)
  refine ⟨U,_,isOpen_interior.preimage q.continuous,?_,mem_interior_iff_mem_nhds.mpr hp,
    he.toHomeomorph,fun _ => rfl⟩
  suffices range (q ∘ (Subtype.val : U → simplex n)) = interior (range q) by
    rw [this]
    exact isOpen_interior
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  · intro hx
    obtain ⟨t,rfl⟩ := interior_subset hx
    exact ⟨⟨t,hx⟩,rfl⟩

omit [T2Space X] in
lemma chart_simplex (e : OpenPartialHomeomorph X (Fin n → ℝ)) {x : X}
    (hx : x ∈ e.source) (h0 : e x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : C(simplex n,X),
      Function.Injective q ∧ q (center n) = x ∧ range q ∈ 𝓝 x ∧
      ∀ t, q t ∈ e.source ∧ e (q t) = coords r t := by
  have ht : 0 ∈ e.target := h0 ▸ e.map_source hx
  obtain ⟨r,hr,h⟩ := small_coords e.open_target ht
  let q : C(simplex n,X) := ⟨fun t => e.symm (coords r t),
    e.symm.continuousOn.comp_continuous
      (coords_cont.comp (continuous_const.prodMk continuous_id)) h⟩
  have he (t) : e (q t) = coords r t := e.right_inv (h t)
  refine ⟨r,hr,q,?_,?_,?_,fun t => ⟨e.map_target (h t),he t⟩⟩
  · intro t u ht'
    apply coords_injective hr
    rw [← he,← he,ht']
  · change e.symm (coords r (center n)) = x
    rw [coords_center,← h0,e.left_inv hx]
  · have hh := e.symm.image_mem_nhds ht (coords_nhds hr)
    rw [← h0,e.left_inv hx,← range_comp] at hh
    exact hh
end IndexGeometry.TOP08.Marking.Local

namespace IndexGeometry.TOP08.MarkedLinearDegree
open scoped Topology
open Matrix CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.PrismHomotopy unitInterval P202Specs.SingularChains P202Specs.SpheresDisks
open SmoothBoundaryOrientation DualCells FlagComparison Structures Marking.Local
open HomologicalComplex P202.LefschetzAbsoluteCohomology
open P202Specs.Topology P202Specs.CellularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {n : ℕ}

def trans (n : ℕ) := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)

def reverseFirst (n : ℕ) : C(simplex (n+1), simplex (n+1)) :=
  ⟨fun x => x.map (trans n), Convexity.StdSimplex.continuous_map ℝ _⟩

lemma reverse_weight (x : simplex (n+1)) (i : Fin (n+2)) :
    (reverseFirst n x).weights i = x.weights (trans n i) := by
  exact Finsupp.mapDomain_equiv_apply x.weights i (f := trans n)

def reversePair (n : ℕ) : simplexPair (n+1) ⟶ simplexPair (n+1) :=
  ⟨TopCat.ofHom (reverseFirst n),by
    rintro x ⟨i,hi⟩
    refine ⟨trans n i,?_⟩
    change (reverseFirst n x).weights _ = 0
    rw [reverse_weight]
    simpa [trans] using hi⟩

/-- The vertex list 0,1,0,2,... has just two faces covering the simplex. -/
def repeatVertex (i : Fin (n+3)) : Fin (n+2) :=
  if i.val = 1 then Fin.succ 0 else if i.val = 2 then 0 else ⟨i.val - 1,by omega⟩

def big (n : ℕ) : C(simplex (n+2),simplex (n+1)) :=
  ⟨fun x => x.map repeatVertex,Convexity.StdSimplex.continuous_map ℝ _⟩

lemma big_face (i : Fin (n+3)) (x : simplex (n+1)) :
    big n (faceInclusion i x) = x.map (repeatVertex ∘ i.succAbove) := by
  change (x.map i.succAbove).map repeatVertex = _
  rw [Convexity.StdSimplex.map_map]
  rfl

abbrev two (n : ℕ) : Fin (n+3) := (Fin.succ (Fin.succ 0))

lemma face_zero :
    face 0 (ordered (big n)) = ordered (reverseFirst n) := by
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_face,ordered,ordered,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext x : 1
  rw [ContinuousMap.comp_apply,big_face]
  suffices repeatVertex ∘ Fin.succAbove (0 : Fin (n+3)) = trans n by
    rw [this]; rfl
  funext i
  simp only [Function.comp_apply,Fin.succAbove_zero,trans,Equiv.swap_apply_def,repeatVertex]
  split_ifs <;> apply Fin.ext <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero] at * <;> try omega

lemma face_two :
    face (two n) (ordered (big n)) = affineSimplex (n+1) := by
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_face,ordered,affineSimplex,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext x : 1
  rw [ContinuousMap.comp_apply,big_face]
  suffices repeatVertex ∘ (two n).succAbove = id by
    rw [this]; simp
  funext i
  simp only [Function.comp_apply,two,Fin.succAbove,repeatVertex,id_eq]
  split_ifs <;> apply Fin.ext <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at * <;> try omega
  rename_i hlt _ _
  have hlt' : i.val < 2 := hlt
  omega

lemma other_face (i : Fin (n+3)) (h : i ≠ 0) (h' : i ≠ two n)
    (x : simplex (n+1)) : big n (faceInclusion i x) ∈ (simplexPair (n+1)).subspace := by
  refine ⟨repeatVertex i,?_⟩
  rw [big_face]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,ha⟩
  have hn := i.succAbove_ne a
  have h0 : i.val ≠ 0 := fun e => h (Fin.ext e)
  have h2 : i.val ≠ 2 := fun e => h' (Fin.ext e)
  simp only [Function.comp_apply,repeatVertex,two] at ha h'
  split_ifs at ha <;> simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero] at * <;> try omega

/-- Deleting vertex 0 or 2 contributes with positive sign. Every other
face is supported in the boundary. -/
lemma reversed_boundary (n : ℕ) :
    relZero (X := simplex (n+1)) (simplexPair (n+1)).subspace
      (Finsupp.single (ordered (reverseFirst n)) 1 - (-1 : ℤ) • affineChain ℤ (n+1) 1) := by
  classical
  let S := (simplexPair (n+1)).subspace
  let z := ordered (big n)
  refine ⟨Finsupp.single z 1,?_⟩
  rw [sup_iff]
  intro u hu
  rw [Finsupp.sub_apply,sub_eq_zero,P202.SingularChains.boundary_single,Finsupp.finsetSum_apply]
  let f (i : Fin (n+3)) := ((-1 : ℤ)^i.val • Finsupp.single (face i z) (1 : ℤ)) u
  have he : ∑ i, f i = ∑ i ∈ ({0,two n} : Finset _), f i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    apply (sup_iff (A := S) _).mp _ u hu
    apply DualCells.sup_mul
    apply sup_single
    intro x
    change simplexEquiv _ _ (face i (ordered (big n))) x ∈ S
    rw [P202.SingularChains.simplexEquiv_face,ordered,Equiv.apply_symm_apply]
    exact other_face i hi.1 hi.2 x
  change _ = ∑ i, f i
  rw [he,Finset.sum_pair (show (0 : Fin (n+3)) ≠ two n from Fin.succ_ne_zero _ |>.symm)]
  simp only [f,z,show (two n).val = 2 from rfl,Fin.val_zero,
    pow_zero,one_smul,neg_smul,sub_neg_eq_add,affineChain,Finsupp.add_apply]
  norm_num
  erw [face_zero (n := n),face_two (n := n)]


lemma image_affine {X : Type} [TopologicalSpace X] (T : Set X)
    (f : simplexPair n ⟶ subPair T)
    (hc : relCycle (X := simplex n) (simplexPair n).subspace (affineChain ℤ n 1)) :
    ∃ hc' : relCycle T (pushL f.map.hom n (affineChain ℤ n 1)),
      (homologyZ n).map f (cls _ _ hc) = cls _ _ hc' := by
  let S := (simplexPair n).subspace
  let z := affineChain ℤ n 1
  let g := relativeMap (ordinaryFunctor ℤ ℤ) f
  have h : g.f (n : ℤ) (quotient S n z) = quotient T n (pushL f.map.hom n z) := by
    have h' := congrArg (fun m => (m.f (n : ℤ)).hom (raw (simplex n) n z))
      (projection_map (ordinaryFunctor ℤ ℤ) f)
    exact h'.trans (congrArg ((π T).f (n : ℤ)) (raw_map f.map.hom z))
  have hc' : relCycle T (pushL f.map.hom n z) := by
    apply cycle_of_quotient
    rw [← h]
    have h' := congrArg (fun m => m.hom (quotient S n z)) (g.comm (n : ℤ) ((n : ℤ)-1))
    refine h'.trans ?_
    change (g.f _).hom ((K S).d _ _ (quotient S n z)) = 0
    rw [quotient_cycle S z hc,map_zero]
  refine ⟨hc',?_⟩
  change homologyMap g (n : ℤ) ((K S).homologyπ _ _) = (K T).homologyπ _ _
  erw [homologyMap_rep]
  apply congrArg ((K T).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K T).iCycles (n : ℤ))).mp inferInstance
  erw [cyclesMap_rep,cyc_eq,cyc_eq]
  exact h

theorem reverse_action (n : ℕ) :
    (homologyZ (n+1)).map (reversePair n) = -𝟙 _ := by
  let S := (simplexPair (n+1)).subspace
  let z := affineChain ℤ (n+1) 1
  obtain ⟨hz,e,he⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ (n+1)
  have hc : relCycle (X := simplex (n+1)) S z := cycle_of_quotient S z (hz 1)
  have hg : IsGenerator ℤ (cls S z hc) := by
    apply (P202.LocalOrientation.generator_map_iff ℤ e _).mp
    rw [show e (cls S z hc) = 1 from he 1]
    exact P202.LocalOrientation.generator_one ℤ
  obtain ⟨hr,er⟩ := image_affine S (reversePair n) hc
  have h : pushL (reversePair n).map.hom (n+1) z =
      Finsupp.single (ordered (reverseFirst n)) 1 :=
    P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom (reverseFirst n)) _ (affineSimplex _) 1
  have eq : (homologyZ (n+1)).map (reversePair n) (cls S z hc) = -(cls S z hc) := by
    refine er.trans (( (cls_multiple S _ z hr hc (-1)).mp ?_).trans ?_)
    · erw [show pushL _ _ (affineChain ℤ (n+1) 1) = _ from h]
      exact reversed_boundary n
    · simp
  ext y
  obtain ⟨m,rfl⟩ := ((generator_zsmul _).mp hg).2 y
  change ((homologyZ (n+1)).map (reversePair n)).hom (m • _) = -(m • cls S z hc)
  rw [map_zsmul,eq]
  exact zsmul_neg (cls S z hc) m

def coordMap (n : ℕ) : C(simplex n,Fin n → ℝ) :=
  ⟨coords 1,coords_cont.comp (continuous_const.prodMk continuous_id)⟩

lemma center_interior (n : ℕ) : InteriorPoint (Marking.Local.center n) := by
  intro i
  rw [center_weights]
  positivity

def coordPair (n : ℕ) : simplexPair n ⟶ origin n :=
  ⟨TopCat.ofHom (coordMap n),fun x hx h =>
    (Marking.Local.incl (center_interior n) ⟨x,hx⟩).property
      (coords_injective zero_lt_one (h.trans (coords_center 1).symm))⟩

lemma coord_iso (n : ℕ) : IsIso ((homologyZ n).map (coordPair n)) := by
  let p := Marking.Local.center n
  let q := coordMap n
  have hi : Function.Injective q := coords_injective zero_lt_one
  have h0 : q p = 0 := coords_center 1
  have hn : Set.range q ∈ 𝓝 (q p) := by
    rw [h0]
    exact coords_nhds zero_lt_one
  obtain ⟨U,V,hu,hv,hp,e,he⟩ := local_restriction q hi p hn
  let f := toPoint (p := p) q (fun _ h => hi h)
  have h₁ := puncture_iso (center_interior n) (n : ℤ)
  have h₂ : IsIso ((homologyZ n).map f) := toPoint_iso q _ hu hv hp e he n
  have hh : IsIso ((homologyZ n).map (puncture (center_interior n) ≫ f)) := by
    rw [Functor.map_comp]
    infer_instance
  let g : localPair (Fin n → ℝ) (q p) ⟶ origin n :=
    ⟨𝟙 _,fun _ h a => h (a.trans h0.symm)⟩
  have hg : IsIso g := by
    exact ⟨⟨⟨𝟙 _,fun _ h a => h (a.trans h0)⟩,rfl,rfl⟩⟩
  change IsIso ((homologyZ n).map ((puncture (center_interior n) ≫ f) ≫ g))
  rw [Functor.map_comp]
  infer_instance


abbrev first (n : ℕ) := flipAxis (0 : Fin (n+1))

def interpolate (s : I) (x : simplex (n+1)) : Fin (n+1) → ℝ :=
  (1-s.val) • coordMap _ (reverseFirst n x) + s.val • (first n *ᵥ coordMap _ x)

/-- Along the interpolation all tail coordinates are unchanged. When
they vanish the two leading weights sum to twice the central weight. -/
lemma interpolate_zero (s : I) (x : simplex (n+1)) (h : interpolate s x = 0) :
    x = Marking.Local.center (n+1) := by
  let c := Marking.Local.center (n+1)
  have tail (i : Fin n) : x.weights i.succ.succ = c.weights i.succ.succ := by
    have ht : trans n i.succ.succ = i.succ.succ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · exact fun he => Fin.succ_ne_zero i (Fin.succ_injective _ he)
    have he := congrFun h i.succ
    simp only [interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,first,flipAxis,
      mulVec_diagonal,Fin.succ_ne_zero,ite_false,Pi.zero_apply] at he
    simp only [coordMap,ContinuousMap.coe_mk,coords] at he
    erw [reverse_weight x i.succ.succ,ht] at he
    rw [center_weights]
    linarith
  have hx := x.total_of_fintype
  have hc := c.total_of_fintype
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hx hc
  simp only [tail] at hx
  have hs : x.weights 0 + x.weights (Fin.succ 0) =
      c.weights 0 + c.weights (Fin.succ 0) := by linarith
  have he := congrFun h 0
  simp only [interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,first,flipAxis,
    mulVec_diagonal,ite_true,Pi.zero_apply,coordMap,ContinuousMap.coe_mk,coords] at he
  erw [reverse_weight x (Fin.succ 0),trans,Equiv.swap_apply_right] at he
  rw [center_weights,center_weights] at hs
  have h0 : x.weights 0 = c.weights 0 := by
    rw [center_weights]
    linear_combination he + s.val * hs
  apply Convexity.StdSimplex.ext
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      rw [center_weights] at h0 ⊢
      linarith
    | succ i => exact tail i

lemma first_action (n : ℕ) (h : (first n).det ≠ 0) : act (first n) h = -𝟙 _ := by
  let H : PairHomotopy (reversePair n ≫ coordPair (n+1))
      (coordPair (n+1) ≫ linearPair (first n) h) := {
    homotopy := {
      toFun := fun z => interpolate z.1 z.2
      continuous_toFun := by
        unfold interpolate
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((coordMap _).continuous.comp ((reverseFirst n).continuous.comp continuous_snd)) |>.add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_const.matrix_mulVec ((coordMap _).continuous.comp continuous_snd)))
      map_zero_left := by
        intro x
        change interpolate 0 x = coordMap _ (reverseFirst n x)
        simp [interpolate]
      map_one_left := by
        intro x
        change interpolate 1 x = first n *ᵥ coordMap _ x
        simp [interpolate] }
    preserves := fun s x hx => (Marking.Local.incl (center_interior (n+1)) x).property
      (interpolate_zero s x.val hx) }
  have e := (P202.PrismHomotopy.relativeHomology ℤ ℤ H ((n+1 : ℕ) : ℤ)).1
  change (homologyZ (n+1)).map _ = (homologyZ (n+1)).map _ at e
  rw [Functor.map_comp,Functor.map_comp,reverse_action] at e
  have hi := coord_iso (n+1)
  apply (cancel_epi ((homologyZ (n+1)).map (coordPair (n+1)))).mp
  unfold act
  rw [← e]
  simp

/-- Conjugate the first reflection by a coordinate permutation. -/
lemma correct_flip (i : Fin n) : Correct (flipAxis i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let S := swap ℝ (0 : Fin (n+1)) i
    have ss : S * S = 1 := swap_mul_self _ _
    have hs : S.det ≠ 0 := by
      have a : (S*S).det ≠ 0 := by simp [ss]
      rw [det_mul] at a
      exact left_ne_zero_of_mul a
    have hf : (first n).det ≠ 0 := by simp [first,det_flipAxis]
    have eq : flipAxis i = S * (first n * S) := by
      apply ext_of_mulVec_single
      intro j
      ext k
      rw [← mulVec_mulVec,← mulVec_mulVec]
      simp only [S,swap_mulVec,Function.comp_apply,first,flipAxis,mulVec_diagonal,
        Equiv.swap_apply_self]
      have he : Equiv.swap 0 i k = 0 ↔ k = i := by
        rw [← (Equiv.swap 0 i).injective.eq_iff (a := k) (b := i),Equiv.swap_apply_right]
      simp only [he]
    intro h
    rw [ite_eq_right (by simp [det_flipAxis])]
    revert h
    rw [eq]
    intro h
    have ht : (first n * S).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hf hs
    rw [act_mul _ _ hs ht,act_mul _ _ hf hs,first_action]
    have one : act S hs ≫ act S hs = 𝟙 _ := by
      rw [← act_mul]
      simp only [ss,act_one]
    simp [one]

theorem linear_degree (n : ℕ) (A : Square n) (h : A.det ≠ 0) :
    act A h = if 0 < A.det then 𝟙 _ else -𝟙 _ :=
  diagonal_transvection_induction_of_det_ne_zero Correct A h
    (fun D hd => correct_diagonal D hd correct_flip)
    correct_transvection (fun _ _ => correct_mul) h

end IndexGeometry.TOP08.MarkedLinearDegree
