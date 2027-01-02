import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.StarPush
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BoundaryPush
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FlagCap

noncomputable section
open Classical P202Specs.SingularChains CategoryTheory
namespace IndexGeometry.TOP08.FlagCap
open LocalSpec DualCells FlagComparison Structures
universe v
variable {X : Type} [TopologicalSpace X] {n p q : ℕ}
variable (L : System.{0,v} X)
set_option backward.isDefEq.respectTransparency false
open scoped Simplicial
open P202Specs.AlexanderWhitney P202.AlexanderWhitney

theorem move_triangle (s : S X n) (x y z : D n) (u : L.F (eval s x)) :
    move L s y z (move L s x y u) = move L s x z u :=
  DFunLike.congr_fun (move_comp L s (ContinuousMap.id _) x y z) u

theorem move_inside (s : S X n) (f : C(D p, D n)) (x y : D p) :
    move L (restrict s f) x y = move L s (f x) (f y) := by
  ext u
  obtain ⟨v, rfl⟩ := (move L s (f x) (f x)).surjective u
  exact (DFunLike.congr_fun (move_comp L s f (f x) x y) v).trans
    (move_triangle L s _ _ _ v).symm

abbrev affine {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) : C(D m,D k) :=
  (SimplexCategory.toTop₀.map f).hom

def pairTerm (a : Co L p) (s : S X n) (f : C(D p,D n)) (g : C(D q,D n)) :=
  incl L (restrict s g) (move L s (f (base p)) (g (base q)) (a (restrict s f)))

def pairAt (a : Co L p) (s : S X n) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) :=
  pairTerm L a s (affine f) (affine g)

theorem affine_comp {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) (g : ⦋k⦌ ⟶ ⦋n⦌) :
    affine (f ≫ g) = (affine g).comp (affine f) :=
  congrArg TopCat.Hom.hom (SimplexCategory.toTop₀.map_comp f g)

theorem pair_face (a : Co L p) (s : S X (n+1)) (f : ⦋p⦌ ⟶ ⦋n⦌)
    (g : ⦋q⦌ ⟶ ⦋n⦌) (i : Fin (n+2)) :
    pairAt L a (face i s) f g =
      pairAt L a s (f ≫ SimplexCategory.δ i) (g ≫ SimplexCategory.δ i) := by
  unfold pairAt
  rw [affine_comp, affine_comp]
  unfold pairTerm
  change incl L (restrict (restrict s (faceInclusion i)) (affine g))
    (move L (restrict s (faceInclusion i)) _ _ _) = _
  rw [move_inside]
  rfl

def between (s : S X n) (f : C(D p,D n)) (g : C(D q,D n)) :
    L.F (pt (restrict s f)) ≃+ L.F (pt (restrict s g)) :=
  move L s (f (base p)) (g (base q))

theorem between_right (s : S X n) (f : C(D p,D n)) (g : C(D (q+1),D n))
    (i : Fin (q+2)) (x : L.F (pt (restrict s f))) :
    edge L (restrict s g) i (between L s f g x) =
    between L s f (g.comp (faceInclusion i)) x :=
  DFunLike.congr_fun (move_comp L s g (f (base p)) (base _) (faceInclusion i (base _))) x

theorem between_left (s : S X n) (f : C(D (p+1),D n)) (g : C(D q,D n))
    (i : Fin (p+2)) (x : L.F (pt (face i (restrict s f)))) :
    between L s f g ((edge L (restrict s f) i).symm x) =
    between L s (f.comp (faceInclusion i)) g x := by
  obtain ⟨y,rfl⟩ := (edge L (restrict s f) i).surjective x
  rw [AddEquiv.symm_apply_apply]
  unfold edge between
  rw [move_inside]
  exact (move_triangle L s (f (base _)) (f (faceInclusion i (base _))) (g (base _)) y).symm

theorem pair_expand (a : Co L p) (s : S X n) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) :
    pairAt L a s f g = incl L (restrict s (affine g))
      (between L s (affine f) (affine g) (a (restrict s (affine f)))) := rfl
theorem pair_d (a : Co L p) (s : S X n) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q+1⦌ ⟶ ⦋n⦌) :
    d L q (pairAt L a s f g) =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val • pairAt L a s f (SimplexCategory.δ i ≫ g) := by
  simp only [pair_expand]
  rw [d_incl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affine_comp]
  exact congrArg (fun x => (-1 : ℤ)^i.val • incl L (face i (restrict s (affine g))) x)
    (between_right L s (affine f) (affine g) i (a (restrict s (affine f))))

theorem pair_δ (a : Co L p) (s : S X n) (f : ⦋p+1⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) :
    pairAt L (δ L a) s f g =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • pairAt L a s (SimplexCategory.δ i ≫ f) g := by
  simp only [pair_expand, δ]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affine_comp, between_left]
  rfl

theorem term_boundary (a : Co L p) (s : S X (p+q+1)) :
    term L (q := q) (by omega) (δ L a) s +
    (-1 : ℤ)^p • d L q (term L (q := q+1) (by omega) a s) =
    ∑ i : Fin (p+q+2), (-1 : ℤ)^i.val • term L (q := q) rfl a (face i s) := by
  have ht {r t m : ℕ} (e : r+t=m) (b : Co L r) (u : S X m) :
      term L e b u = pairAt L b u (intervalInclusion 0 r m (by omega))
        (intervalInclusion r t m e.le) := rfl
  simp only [ht, pair_δ, pair_d, pair_face]
  rw [Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := q+1), sum_split p q]
  simp only [front_face_left, back_face_left, front_face_right, back_face_right,
    front_last, back_zero, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_smul, pow_add, mul_smul, smul_add, Finset.smul_sum,
    neg_one_zsmul, smul_neg, pow_succ]
  abel

def capLinear (e : p+q=n) (a : Co L p) : ZChain X n →ₗ[ℤ] Cn L q :=
  Finsupp.linearCombination ℤ (term L e a)

theorem cap_boundary (a : Co L p) (z : ZChain X (p+q+1)) :
    cap L (q := q) (by omega) (δ L a) z +
      (-1 : ℤ)^p • d L q (cap L (q := q+1) (by omega) a z) =
      cap L (q := q) rfl a (integralD X (p+q) z) := by
  suffices H : capLinear L (q := q) (n := p+q+1) (by omega) (δ L a) +
      (-1 : ℤ)^p • (d L q).comp (capLinear L (q := q+1) (by omega) a) =
      (capLinear L (q := q) rfl a).comp (integralD X (p+q)) from
    DFunLike.congr_fun H z
  apply Finsupp.lhom_ext
  intro s m
  suffices H : ∀ f g : ZChain X (p+q+1) →ₗ[ℤ] Cn L q,
      f (Finsupp.single s 1) = g (Finsupp.single s 1) →
      f (Finsupp.single s m) = g (Finsupp.single s m) by
    apply H
    have hb : integralD X (p+q) (Finsupp.single s 1) = ∑ i : Fin (p+q+2),
        (-1 : ℤ)^i.val • Finsupp.single (face i s) (1 : ℤ) :=
      P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hb,
      map_sum, map_zsmul, capLinear,
      Finsupp.linearCombination_single, one_smul]
    exact term_boundary L a s
  intro f g h
  rw [show Finsupp.single s m = m • Finsupp.single s (1 : ℤ) by simp,
    map_zsmul, map_zsmul, h]

theorem cap_support {A B : Set X} (e : p+q=n) (a : Co L p) (ha : vanishes L A a)
    (z : ZChain X n) (hz : ∀ s ∈ z.support, inside A (front e s) ∨ inside B (back e s)) :
    onSet L B (cap L e a z) := by
  intro t ht
  let P := DirectSum.component ℤ (S X q) (fun i => L.F (pt i)) t
  change P (∑ s ∈ z.support, z s • term L e a s) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_zsmul]
  rcases hz s hs with h | h
  · unfold term
    rw [ha _ h, map_zero, map_zero, map_zero, smul_zero]
  · have hne : t ≠ back e s := fun he => ht (he.symm ▸ h)
    have H : P (term L e a s) = 0 := DirectSum.of_eq_of_ne _ _ _ hne
    rw [H, smul_zero]

theorem cap_relative {A B T : Set X} (h : T ⊆ A ∨ T ⊆ B) (e : p+q=n)
    (a : Co L p) (ha : vanishes L A a) (z : ZChain X n) (hz : supported T z) :
    onSet L B (cap L e a z) := by
  apply cap_support L e a ha
  intro s hs
  rcases h with h | h
  · exact Or.inl fun x => h (hz s hs (affine (intervalInclusion 0 p n (by omega)) x))
  · exact Or.inr fun x => h (hz s hs (affine (intervalInclusion p q n e.le) x))

theorem incidence {A B T : Set X} (h : T ⊆ A ∨ T ⊆ B) (a : Co L p)
    (ha : vanishes L A a) (z : ZChain X (p+q+1)) (hz : relCycle T z) :
    onSet L B (d L q (cap L (q := q+1) (by omega) a z) -
      (-1 : ℤ)^(p+1) • cap L (q := q) (by omega) (δ L a) z) := by
  have H := cap_relative L h (q := q) rfl a ha (integralD X (p+q) z) hz
  rw [← cap_boundary L] at H
  have hh : (-1 : ℤ)^p * (-1 : ℤ)^p = 1 := by rw [← mul_pow]; simp
  have aux {k : ℕ} (x y : Cn L k) (he : onSet L B (x + (-1 : ℤ)^p • y)) :
      onSet L B (y - (-1 : ℤ)^(p+1) • x) := by
    have E : y - (-1 : ℤ)^(p+1) • x = (-1 : ℤ)^p • (x + (-1 : ℤ)^p • y) := by
      rw [smul_add, smul_smul, hh, one_smul, pow_succ]
      simp [add_comm]
    rw [E]
    intro t ht
    change (-1 : ℤ)^p • (x + (-1 : ℤ)^p • y) t = 0
    rw [he t ht, smul_zero]
  exact aux _ _ H

theorem cap_zero (e : p+q=n) (z : ZChain X n) : cap L e (0 : Co L p) z = 0 := by
  have h := cap_support L (A := Set.univ) (B := ∅) e (0 : Co L p)
    (fun _ _ => rfl) z (fun _ _ => Or.inl (fun _ => Set.mem_univ _))
  apply DirectSum.ext_component ℤ
  intro t
  exact h t (fun H => H (base _))

theorem cap_cycle {A B T : Set X} (h : T ⊆ A ∨ T ⊆ B)
    (e : p+q=n) (a : Co L p) (ha : cocycle L A a)
    (z : ZChain X n) (hz : relCycle T z) : cycle L B (cap L e a z) := by
  subst n
  cases q with
  | zero => trivial
  | succ q =>
    have H := incidence L h a ha.1 (q := q) z hz
    rw [ha.2, cap_zero, smul_zero, sub_zero] at H
    exact H

theorem cap_exact {A B T : Set X} (h : T ⊆ A ∨ T ⊆ B)
    (e : p+q=n) (a : Co L p) (ha : exactCo L A a)
    (z : ZChain X n) (hz : relCycle T z) : bounds L B (cap L e a z) := by
  cases p with
  | zero =>
    change a = 0 at ha
    rw [ha, cap_zero]
    exact ⟨0, by rw [map_zero, sub_zero]; intro t _; rfl⟩
  | succ p =>
    obtain ⟨b,hb,rfl⟩ := ha
    have en : n = p+q+1 := by omega
    subst en
    have H := cap_relative L h (q := q) rfl b hb (integralD X (p+q) z) hz
    rw [← cap_boundary L] at H
    refine ⟨-((-1 : ℤ)^p • cap L (q := q+1) (by omega) b z), ?_⟩
    rw [map_neg, map_zsmul, sub_neg_eq_add]
    exact H



variable {V : Type} {K : Structures.Complex V} {h : Triangulation K X}

lemma cap_chains (e : p+q=n) (a : Co L p) {w : ZChain X n} (hw : oriented h w) :
    chains h (cap L e a w) := by
  intro t ht
  let P := DirectSum.component ℤ (S X q) (fun i => L.F (pt i)) t
  change P (∑ s ∈ w.support, w s • term L e a s) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hb := ((FlagComparison.closure h).2 e s ((hw.1 s).mp hs)).2
  have hne : t ≠ back e s := fun he => ht (he.symm ▸ hb)
  have H : P (term L e a s) = 0 := DirectSum.of_eq_of_ne _ _ _ hne
  rw [map_zsmul,H,smul_zero]

lemma cap_agree (e : p+q=n) {a b : Co L p} {w : ZChain X n} (hw : oriented h w)
    (hab : ∀ s, simplex h s → a s = b s) : cap L e a w = cap L e b w := by
  unfold cap Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  change w s • term L e a s = w s • term L e b s
  unfold term
  rw [hab _ (((FlagComparison.closure h).2 e s ((hw.1 s).mp hs)).1)]

theorem descent (M : PLManifold) [CompactSpace M] (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M) (hp : PLTriangulation (patches M.data.atlas) K h)
    {w : ZChain M M.dim} (hw : oriented h w) (hc : relCycle (bd M) w)
    (E : System.{0,v} M) {A B : Set M}
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) (e : p+q=M.dim)
    (a : Co E p) (ha : flagCocycle h E A a) :
    chains h (cap E e a w) ∧ cycle E B (cap E e a w) ∧
    (flagExact h E A a → flagBounds h E B (cap E e a w)) := by
  have hA : A = ∅ ∨ A = bd M := by tauto
  have hB : B = ∅ ∨ B = bd M := by tauto
  have ht : bd M ⊆ A ∨ bd M ⊆ B := by
    rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl Set.Subset.rfl
    · exact .inr Set.Subset.rfl
  have H := comparison M K hf h hp E A hA p
  obtain ⟨b,hb,he⟩ := H.2.2.2.1 a ha
  rw [← cap_agree E e hw he]
  have h1 := cap_chains E e b hw
  have h2 := cap_cycle E ht e b hb w hc
  refine ⟨h1,h2,fun hex => (comparison M K hf h hp E B hB q).2.1 _ h1 h2
    (cap_exact E ht e b (H.2.2.1 b hb ?_) w hc)⟩
  cases p with
  | zero =>
    intro s hs
    exact (he s hs).trans (hex s hs)
  | succ k =>
    obtain ⟨c,hc',he'⟩ := hex
    exact ⟨c,hc',fun s hs => (he' s hs).trans (he s hs).symm⟩


open SmoothManifolds.ModelData Set

lemma meets_interior {A : Set X} {z w : ZChain X n} (hz : fundamental A z)
    (hw : relZero A (w-z)) (x : X) (hx : x ∉ A) :
    ∃ s ∈ w.support, ¬inside A s ∧ x ∈ range (eval s) := by
  by_contra! H
  have hs : supported {x}ᶜ w := by
    intro s h t e
    have he : eval s t = x := e
    exact H s h (fun hi => hx (he ▸ hi t)) ⟨t,he⟩
  have h0 : relCycle {x}ᶜ (0 : ZChain X n) := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported _ (integralD X n 0)
      rw [map_zero]
      exact sup_zero
  have h1 : relZero {x}ᶜ (0 - (1 : ℤ) • z) := by
    obtain ⟨u,hu⟩ := hw
    have hu' : supported {x}ᶜ (w-z-integralD X n u) := by
      intro s h t e
      exact hx ((show eval s t = x from e) ▸ hu s h t)
    refine ⟨u,?_⟩
    change supported {x}ᶜ (0 - (1 : ℤ) • z - integralD X n u)
    rw [one_smul,show 0-z-integralD X n u = (w-z-integralD X n u)-w by abel]
    exact sup_sub hu' hs
  have hzero : relZero {x}ᶜ (0 - (0 : ℤ) • z) := by
    refine ⟨0,?_⟩
    change supported _ (0 - (0 : ℤ) • z - integralD X n 0)
    rw [zero_smul,map_zero,sub_zero,sub_zero]
    exact sup_zero
  exact zero_ne_one ((hz.2 x hx _ h0).unique hzero h1)

-- Adapted to topological charts from SmoothManifolds Ch07 TensorLieDerivative.
theorem model_interior_dense (n : ℕ) (a : SmoothManifolds.ModelKind) :
    Dense (Set.ofPred (fun z : ModelSpace n a => z.val ∈ interior (modelSet n a))) := by
  rw [Subtype.dense_iff]
  have himage : (Subtype.val '' (Set.ofPred (fun z : ModelSpace n a => z.val ∈ interior (modelSet n a)))) =
      interior (modelSet n a) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz; exact ⟨⟨z, interior_subset hz⟩, hz, rfl⟩
  rw [himage]
  cases a with
  | euclidean => simp [modelSet]
  | halfSpace =>
    cases n with
    | zero => simp [modelSet, halfSpaceSet]
    | succ n =>
      have hconv : Convex ℝ (modelSet (n + 1) .halfSpace) := by
        intro x hx y hy α β hα hβ _
        exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
      have hopen : IsOpen (Set.ofPred (fun z : Euclidean (n+1) => 0 < z (Fin.last n))) :=
        isOpen_lt continuous_const (continuous_apply (Fin.last n))
      have hnonempty : (interior (modelSet (n + 1) .halfSpace)).Nonempty := by
        have hsub : (Set.ofPred (fun z : Euclidean (n+1) => 0 < z (Fin.last n))) ⊆
            modelSet (n + 1) .halfSpace := by
          intro z hz
          change 0 ≤ z (Fin.last n)
          exact le_of_lt hz
        refine ⟨fun _ => 1, (interior_maximal hsub hopen) ?_⟩
        change (0 : ℝ) < 1
        exact zero_lt_one
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hnonempty]
      exact subset_closure

lemma interior_dense (M : PLManifold) : Dense (bd M)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨p,hpU⟩ := hUne
  obtain ⟨c,_,hp⟩ := M.data.covers p
  have hopen := c.isOpen_inter_preimage_symm hU
  have hne : (c.target ∩ c.symm ⁻¹' U).Nonempty :=
    ⟨c p,c.map_source hp,by simpa only [mem_preimage,c.left_inv hp] using hpU⟩
  obtain ⟨z,hz,hzi⟩ := (model_interior_dense M.dim M.kind).inter_open_nonempty _ hopen hne
  refine ⟨c.symm z,hz.2,interior_image M hU Subtype.val continuous_subtype_val
    Subtype.val_injective ⟨c.symm z,hz.2⟩ c (c.map_target hz.1) ?_⟩
  change (c (c.symm z)).val ∈ interior (modelSet M.dim M.kind)
  rw [c.right_inv hz.1]
  exact hzi

theorem covers (M : PLManifold) {z w : ZChain M M.dim} (hz : fundamental (bd M) z)
    (hw : relZero (bd M) (w-z)) (x : M) :
    ∃ s ∈ w.support, ¬inside (bd M) s ∧ x ∈ range (eval s) := by
  have := M.data.hausdorff
  let T := w.support.filter fun s => ¬inside (bd M) s
  have hclosed : IsClosed (⋃ s ∈ T, range (eval s)) :=
    T.finite_toSet.isClosed_biUnion fun s _ => (isCompact_range (eval s).continuous).isClosed
  have hsub : (bd M)ᶜ ⊆ ⋃ s ∈ T, range (eval s) := by
    intro y hy
    obtain ⟨s,hs,hi,he⟩ := meets_interior hz hw y hy
    exact mem_iUnion₂.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hi⟩,he⟩
  obtain ⟨s,hs,he⟩ := mem_iUnion₂.mp (closure_minimal hsub hclosed (interior_dense M x))
  exact ⟨s,(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2,he⟩

lemma connect_zero (s t : S X 0) (γ : Path (pt s) (pt t)) :
    ∃ e : S X 1, face 0 e = s ∧ face 1 e = t := by
  let u : D 1 → unitInterval := fun x => ⟨x.weights 0,x.nonneg _,by
    have H := (Fin.sum_univ_two (fun i => x.weights i)).symm.trans x.total_of_fintype
    exact (le_add_of_nonneg_right (x.nonneg 1)).trans_eq H⟩
  have cu : Continuous u := (Convexity.StdSimplex.continuous_weights_apply ℝ 0).subtype_mk _
  let e : S X 1 := (simplexEquiv (TopCat.of X) 1).symm ⟨γ ∘ u,γ.continuous.comp cu⟩
  have hw (i : Fin 2) (x : D 0) : (faceInclusion i x).weights i = 0 := by
    erw [P202.SingularChains.faceInclusion_weights i x]
    exact Finsupp.mapDomain_of_notMem_range _ i (by
      rintro ⟨j,hj⟩
      exact i.succAbove_ne j hj)
  refine ⟨e,?_,?_⟩
  · apply (simplexEquiv (TopCat.of X) 0).injective
    ext x
    change γ (u (faceInclusion 0 x)) = eval s x
    rw [show u (faceInclusion 0 x) = 0 from Subtype.ext (hw 0 x),γ.source,zero_unique x]
  · apply (simplexEquiv (TopCat.of X) 0).injective
    ext x
    change γ (u (faceInclusion 1 x)) = eval t x
    have H := (Fin.sum_univ_two (fun i => (faceInclusion 1 x).weights i)).symm.trans
      (faceInclusion 1 x).total_of_fintype
    rw [hw 1,add_zero] at H
    rw [show u (faceInclusion 1 x) = 1 from Subtype.ext H,γ.target,zero_unique x]

lemma cap_first_zero (a : Co L 0) (e : 0+n=n) {w : ZChain X n} (hw : oriented h w)
    {s : S X n} (hs : s ∈ w.support) (he : cap L e a w s = 0) :
    a (front e s) = 0 := by
  let P := DirectSum.component ℤ (S X n) (fun i => L.F (pt i)) s
  change P (∑ t ∈ w.support, w t • term L e a t) = 0 at he
  rw [map_sum,Finset.sum_eq_single_of_mem s hs] at he
  · rw [map_zsmul] at he
    have h0 : P (term L e a s) = 0 := by
      rcases hw.2 s hs with H|H <;> simpa [H] using he
    have hinj (t : S X n) (ht : t = s) (x : L.F (pt t)) (hx : P (incl L t x) = 0) :
        x = 0 := by
      subst t
      exact (DirectSum.of_eq_same (β := fun i : S X n => L.F (pt i)) s x).symm.trans hx
    unfold term at h0
    have H := hinj _ (interval_self s) _ h0
    exact (AddEquiv.map_eq_zero_iff _).mp H
  · intro t _ ht
    rw [map_zsmul]
    have H : P (term L e a t) = 0 :=
      DirectSum.of_eq_of_ne _ _ _ (fun he => ht ((interval_self t).symm.trans he.symm))
    rw [H,smul_zero]

lemma propagate (b : Co L 0) (hb : δ L b = 0) (s t : S X 0)
    (γ : Path (pt s) (pt t)) (ht : b t = 0) : b s = 0 := by
  obtain ⟨r,rfl,rfl⟩ := connect_zero s t γ
  have H := congrFun hb r
  unfold δ at H
  rw [Fin.sum_univ_two] at H
  simpa [ht] using H

lemma joined_inside (s : S X n) (t r : S X 0)
    (ht : pt t ∈ range (eval s)) (hr : pt r ∈ range (eval s)) : Joined (pt t) (pt r) := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hr
  rw [← hx,← hy]
  exact ⟨(PathConnectedSpace.somePath x y).map (eval s).continuous⟩

theorem injective_zero (M : PLManifold) [CompactSpace M] (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M) (hp : PLTriangulation (patches M.data.atlas) K h)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hr : relZero (bd M) (w-z))
    (E : System.{0,v} M) {A B : Set M}
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) (e : 0+M.dim=M.dim)
    (a : Co E 0) (ha : flagCocycle h E A a) (hb : flagBounds h E B (cap E e a w)) :
    flagExact h E A a := by
  obtain ⟨u,hu,he⟩ := hb
  rw [high_chains_eq_zero M (Nat.lt_succ_self _) hu,map_zero,sub_zero] at he
  have hA : A = ∅ ∨ A = bd M := by tauto
  obtain ⟨b,hb,hab⟩ := (comparison M K hf h hp E A hA 0).2.2.2.1 a ha
  intro t ht
  obtain ⟨s,hs,hi,hx⟩ := covers M hz hr (pt t)
  have hn : ¬ inside B s := by
    rcases hAB with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact fun h => h (base _)
    · exact hi
  obtain ⟨γ⟩ := joined_inside s t (front e s) hx
    ⟨affine (intervalInclusion 0 0 M.dim (by omega)) (base 0),rfl⟩
  rw [← hab t ht]
  apply propagate E b hb.2 t (front e s) γ
  rw [hab _ (((FlagComparison.closure h).2 e s ((hw.1 s).mp hs)).1)]
  exact cap_first_zero E a e hw hs (he s hn)

lemma cap_add (e : p+q=n) (a b : Co L p) (w : ZChain X n) :
    cap L e (a+b) w = cap L e a w + cap L e b w := by
  unfold cap Finsupp.sum
  simp only [term,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]

lemma last_spike (e : n+0=n) {w : ZChain X n} (hw : oriented h w)
    {s : S X n} (hs : s ∈ w.support) (x : L.F (pt (back e s))) :
    ∃ a : Co L n, (∀ t, t ≠ s → a t = 0) ∧ cap L e a w = incl L (back e s) x := by
  let f := between L s (affine (intervalInclusion 0 n n (by omega)))
    (affine (intervalInclusion n 0 n e.le))
  let a : Co L n := Pi.single (front e s) (f.symm (w s • x))
  have hf (t : S X n) : front e t = t := interval_self t
  refine ⟨a,fun t ht => Pi.single_eq_of_ne (by rwa [hf]) _,?_⟩
  change (∑ t ∈ w.support, w t • term L e a t) = _
  rw [Finset.sum_eq_single_of_mem s hs]
  · change w s • incl L (back e s) (f (a (front e s))) = _
    have ha : a (front e s) = f.symm (w s • x) := Pi.single_eq_same _ _
    rw [ha,AddEquiv.apply_symm_apply,map_zsmul,smul_smul]
    rcases hw.2 s hs with H|H <;> simp [H]
  · intro t _ ht
    have ha : a (front e t) = 0 := Pi.single_eq_of_ne (by rwa [hf,hf]) _
    unfold term
    rw [ha,map_zero,map_zero,smul_zero]

lemma last_represent (M : PLManifold) (h : Triangulation K M)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hr : relZero (bd M) (w-z)) (E : System.{0,v} M)
    (e : M.dim+0=M.dim) (y : Cn E 0) :
    ∃ a : Co E M.dim, vanishes E (bd M) a ∧
      ∃ u : Cn E 1, y - cap E e a w = d E 0 u := by
  induction y using DirectSum.induction_on with
  | zero =>
    refine ⟨0,fun _ _ => rfl,0,?_⟩
    rw [cap_zero,sub_zero,map_zero]
  | add y t hy ht =>
    obtain ⟨a,ha,u,hu⟩ := hy
    obtain ⟨b,hb,v,hv⟩ := ht
    refine ⟨a+b,fun s hs => by simp [ha s hs,hb s hs],u+v,?_⟩
    rw [cap_add,add_sub_add_comm,hu,hv,map_add]
  | of t x =>
    obtain ⟨s,hs,hi,hx⟩ := covers M hz hr (pt t)
    obtain ⟨γ⟩ := joined_inside s t (back e s) hx
      ⟨affine (intervalInclusion M.dim 0 M.dim e.le) (base 0),rfl⟩
    obtain ⟨r,hrt,hrs⟩ := connect_zero t (back e s) γ
    subst t
    let u := (edge E r 0).symm x
    have H (t' : S M 0) (ht' : t' = back e s) (v : E.F (pt t')) :
        ∃ a : Co E M.dim, vanishes E (bd M) a ∧ cap E e a w = incl E t' v := by
      subst t'
      obtain ⟨a,ha,he⟩ := last_spike E e hw hs v
      exact ⟨a,fun t ht => ha t (fun h => hi (h ▸ ht)),he⟩
    obtain ⟨a,ha,he⟩ := H _ hrs (edge E r 1 u)
    refine ⟨a,ha,incl E r u,?_⟩
    rw [he,d_incl,Fin.sum_univ_two]
    simp only [u,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
      AddEquiv.apply_symm_apply,sub_eq_add_neg]
    rfl

theorem surjective_last (M : PLManifold) [CompactSpace M] (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M) (hp : PLTriangulation (patches M.data.atlas) K h)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hr : relZero (bd M) (w-z))
    (E : System.{0,v} M) {A B : Set M}
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) (e : M.dim+0=M.dim)
    (y : Cn E 0) (hy : chains h y) :
    ∃ a : Co E M.dim, flagCocycle h E A a ∧ flagBounds h E B (y - cap E e a w) := by
  obtain ⟨a,ha,u,hu⟩ := last_represent M h hz hw hr E e y
  have hB : B = ∅ ∨ B = bd M := by tauto
  refine ⟨a,⟨?_,?_⟩,(comparison M K hf h hp E B hB 0).2.1 _ ?_ trivial ?_⟩
  · intro s _ hs
    rcases hAB with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ha _ hs
    · exact False.elim (hs (base _))
  · intro s hs
    exact False.elim ((Nat.lt_succ_self _).not_ge (simplex_dim M hs))
  · intro s hs
    rw [DFinsupp.sub_apply,hy s hs,cap_chains E e a hw s hs,sub_zero]
  · exact ⟨u,by rw [hu,sub_self]; intro s _; rfl⟩
private theorem interval_sum (a k : ℕ) (h : a+k ≤ n) (x : D k)
    (u : Fin (n+1) → ℝ) :
    (∑ i, (affine (intervalInclusion a k n h) x).weights i * u i) =
    ∑ j, x.weights j * u ⟨a+j.val, by omega⟩ := by
  unfold affine
  erw [interval_weights a k n h x]
  let f : Fin (k+1) → Fin (n+1) := fun j => ⟨a+j.val, by omega⟩
  have H : (x.weights.mapDomain f).sum (fun i r => r * u i) =
      x.weights.sum (fun j r => r * u (f j)) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at H
  exact H

lemma interval_blend {s : S X n} {f : Fin (n+1) → Finset V}
    (he : ∀ u, (h.symm (eval s u)).val = blend f u)
    (a k : ℕ) (ha : a+k ≤ n) (t : D k) :
    (h.symm (eval (interval s a k ha) t)).val =
      blend (fun j : Fin (k+1) => f ⟨a+j.val,by omega⟩) t := by
  funext v
  change (h.symm (eval s (affine (intervalInclusion a k n ha) t))).val v = _
  rw [he]
  exact interval_sum a k ha t (fun i => bary (f i) v)

lemma common_interval {s : S X n} {f : Fin (n+1) → Finset V}
    (hf : StrictMono f) (he : ∀ u, (h.symm (eval s u)).val = blend f u)
    (a k : ℕ) (ha : a+k ≤ n) :
    common h (interval s a k ha) = f ⟨a,by omega⟩ := by
  have hm : StrictMono (fun j : Fin (k+1) => f ⟨a+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  exact common_eq_first hm (interval_blend he a k ha)

lemma back_rank (e : p+q=n) {s : S X n} (hs : flag h s) :
    (common h (back e s)).card = p+1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [show common h (back e s) = f ⟨p,by omega⟩ from
    common_interval hf (fun t => funext (he t)) p q e.le]
  exact (hK _).2

theorem block_support (e : p+q=n) (a : Co L p) {w : ZChain X n} (hw : oriented h w)
    (t : S X q) (ht : cap L e a w t ≠ 0) :
    (common h t).card = p+1 := by
  by_contra hn
  apply ht
  let P := DirectSum.component ℤ (S X q) (fun i => L.F (pt i)) t
  change P (∑ s ∈ w.support, w s • term L e a s) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hne : t ≠ back e s := fun he => hn (he.symm ▸ back_rank e ((hw.1 s).mp hs))
  have H : P (term L e a s) = 0 := DirectSum.of_eq_of_ne _ _ _ hne
  rw [map_zsmul,H,smul_zero]

lemma blend_unique {s : S X n} {f g : Fin (n+1) → Finset V}
    (hf : StrictMono f) (hg : StrictMono g)
    (he : ∀ u, (h.symm (eval s u)).val = blend f u)
    (he' : ∀ u, (h.symm (eval s u)).val = blend g u) : f = g := by
  funext i
  exact (common_interval hf he i.val 0 (by omega)).symm.trans
    (common_interval hg he' i.val 0 (by omega))

lemma split_injective (e : p+q=n) {s t : S X n} (hs : flag h s) (ht : flag h t)
    (h1 : front e s = front e t) (h2 : back e s = back e t) : s = t := by
  obtain ⟨f,hf,_,he⟩ := hs
  obtain ⟨g,hg,_,he'⟩ := ht
  have H (a k : ℕ) (ha : a+k ≤ n) (ha' : interval s a k ha = interval t a k ha) :
      (fun j : Fin (k+1) => f ⟨a+j.val,by omega⟩) =
      (fun j : Fin (k+1) => g ⟨a+j.val,by omega⟩) := by
    apply blend_unique (h := h) (s := interval s a k ha)
    · exact fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
    · exact fun _ _ hij => hg (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
    · exact interval_blend (s := s) (h := h) (f := f) (fun t => funext (he t)) _ _ _
    · rw [ha']
      exact interval_blend (s := t) (h := h) (f := g) (fun t => funext (he' t)) _ _ _
  have hfg : f = g := by
    funext i
    by_cases hi : i.val ≤ p
    · simpa using congrFun (H 0 p (by omega) h1) ⟨i.val,by omega⟩
    · simpa [Nat.add_sub_of_le (Nat.le_of_lt (lt_of_not_ge hi))] using
        congrFun (H p q e.le h2) ⟨i.val-p,by omega⟩
  subst g
  apply (simplexEquiv (TopCat.of X) n).injective
  ext u
  apply h.symm.injective
  exact Subtype.ext (funext fun v => (he u v).trans (he' u v).symm)

/-- A single front contributes precisely its transported coefficient, with
the orientation of the unique full flag, at the paired back. -/
theorem local_degree (e : p+q=n) {w : ZChain X n} (hw : oriented h w)
    {s : S X n} (hs : s ∈ w.support) (a : Co L p)
    (ha : ∀ t, t ≠ front e s → a t = 0) :
    cap L e a w (back e s) = w s •
      between L s (affine (intervalInclusion 0 p n (by omega)))
        (affine (intervalInclusion p q n e.le)) (a (front e s)) := by
  let P := DirectSum.component ℤ (S X q) (fun i => L.F (pt i)) (back e s)
  change P (∑ t ∈ w.support, w t • term L e a t) = _
  rw [map_sum,Finset.sum_eq_single_of_mem s hs]
  · rw [map_zsmul]
    exact congrArg (fun x : L.F (pt (back e s)) => w s • x)
      (DirectSum.of_eq_same (β := fun i : S X q => L.F (pt i)) (back e s) _)
  · intro t ht hn
    rw [map_zsmul]
    by_cases H : back e s = back e t
    · have hne : front e t ≠ front e s :=
        fun h1 => hn (split_injective e ((hw.1 t).mp ht) ((hw.1 s).mp hs) h1 H.symm)
      unfold term
      rw [ha _ hne,map_zero,map_zero,map_zero,smul_zero]
    · have H0 : P (term L e a t) = 0 := DirectSum.of_eq_of_ne _ _ _ H
      rw [H0,smul_zero]

theorem flag_incidence {A B T : Set X} (hT : T ⊆ A ∨ T ⊆ B)
    (e : p+(q+1)=n) (a : Co L p) (ha : ∀ s, simplex h s → inside A s → a s = 0)
    {w : ZChain X n} (hw : oriented h w) (hc : relCycle T w) :
    onSet L B (d L q (cap L e a w) -
      (-1 : ℤ)^(p+1) • cap L (q := q) (by omega) (δ L a) w) := by
  obtain ⟨b,hb,h1,h2⟩ := extend_relative h a ha
  rw [← cap_agree L e hw h1, ← cap_agree L (q := q) (by omega) hw h2]
  have hn : n = p+q+1 := by omega
  subst n
  exact incidence L hT b hb w hc

theorem flag_separation {h : Triangulation K X} {B : Set X} (hb : faceClosed h B)
    (e : p+q=n) (s : S X n) (hs : flag h s) :
    inside B (front e s) ∨ inside Bᶜ (back e s) := by
  obtain ⟨f,hf,hcard,hw⟩ := hs
  by_cases H : ∃ t, eval (back e s) t ∈ B
  · obtain ⟨t,ht⟩ := H
    left
    intro r
    apply hb _ ht
    intro v hv
    change (h.symm (eval s (affine (intervalInclusion p q n e.le) t))).val v = 0 at hv
    change (h.symm (eval s (affine (intervalInclusion 0 p n (by omega)) r))).val v = 0
    rw [hw, interval_sum] at hv ⊢
    apply Finset.sum_eq_zero
    intro i _
    have hn : v ∉ f ⟨0+i.val, by omega⟩ := by
      intro hi
      obtain ⟨j,hj⟩ := t.support_weights_nonempty
      have hp : 0 < t.weights j := lt_of_le_of_ne (t.nonneg j) (Ne.symm (Finsupp.mem_support_iff.mp hj))
      have hm : v ∈ f ⟨p+j.val, by omega⟩ :=
        hf.monotone (show (⟨0+i.val, by omega⟩ : Fin (n+1)) ≤ ⟨p+j.val, by omega⟩
          from Fin.le_iff_val_le_val.mpr (by dsimp; omega)) hi
      apply (ne_of_gt _ ) hv
      apply Finset.sum_pos' _ ⟨j, Finset.mem_univ _, ?_⟩
      · intro l _
        apply mul_nonneg (t.nonneg l)
        split <;> positivity
      · rw [ite_eq_left hm, (hcard _).2]
        positivity
    rw [ite_eq_right hn, mul_zero]
  · exact Or.inr (fun t ht => H ⟨t,ht⟩)

theorem omit_boundary {A : Set X} (hA : faceClosed h A) (e : p+q=n) (a : Co L p)
    (ha : ∀ s, simplex h s → inside A s → a s = 0)
    {w : ZChain X n} (hw : oriented h w) : onSet L Aᶜ (cap L e a w) := by
  obtain ⟨b,hb,h1,_⟩ := extend_relative h a ha
  rw [← cap_agree L e hw h1]
  exact cap_support L e b hb w (fun s hs => flag_separation hA e s ((hw.1 s).mp hs))


section Reduction
variable (h : Triangulation K X) (A B : Set X) (w : ZChain X n)

/-- Acyclicity of the kernel of the projection to dual blocks, in positive
cochain degrees. Both equalities on chains are modulo the target boundary. -/
def kernelFilling : Prop :=
  ∀ p q (e : p+1+q=n) (a : Co L (p+1)), flagCocycle h L A a →
    onSet L B (cap L e a w) →
    ∃ b : Co L p, vanishes L A b ∧ (∀ s, simplex h s → δ L b s = a s) ∧
      onSet L B (cap L (q := q+1) (by omega) b w)

/-- Elimination of flags modulo dual blocks. A chain with boundary in the
block image is homologous modulo the boundary subcomplex to a block chain. -/
def blockFilling : Prop :=
  ∀ p q (e : p+(q+1)=n) (y : Cn L (q+1)), chains h y →
    (∃ a : Co L (p+1), vanishes L A a ∧
      onSet L B (d L q y - (-1 : ℤ)^(p+1) • cap L (q := q) (by omega) a w)) →
    ∃ b : Co L p, vanishes L A b ∧ flagBounds h L B (y - cap L e b w)

variable {h A B w} {T : Set X}

lemma unsign {k : ℕ} (i : ℕ) (y : Cn L k)
    (hy : onSet L B ((-1 : ℤ)^i • y)) : onSet L B y := by
  have h1 : (-1 : ℤ)^i * (-1 : ℤ)^i = 1 := by rw [← mul_pow]; simp
  intro s hs
  have H := hy s hs
  change (-1 : ℤ)^i • y s = 0 at H
  have H' := congrArg (fun x : L.F (pt s) => (-1 : ℤ)^i • x) H
  simpa only [smul_smul,h1,one_smul,smul_zero] using H'

theorem fill_pair (hT : T ⊆ A ∨ T ⊆ B) (hw : oriented h w) (hc : relCycle T w)
    (hk : kernelFilling L h A B w) (hd : blockFilling L h A B w)
    (e : p+(q+1)=n) (a : Co L (p+1)) (ha : cocycle L A a)
    (y : Cn L (q+1)) (hy : chains h y)
    (hr : onSet L B (d L q y - (-1 : ℤ)^(p+1) • cap L (q := q) (by omega) a w)) :
    ∃ b : Co L p, vanishes L A b ∧ (∀ s, simplex h s → δ L b s = a s) ∧
      flagBounds h L B (y - cap L e b w) := by
  obtain ⟨b,hb,u,hu,he⟩ := hd p q e y hy ⟨a,ha.1,hr⟩
  have H := flag_incidence L hT e b (fun s _ => hb s) hw hc
  have D := onSet_boundary he
  rw [map_sub,map_sub,d_squared,sub_zero] at D
  have h0 := onSet_sub H (onSet_sub hr D)
  have e' : p+1+q=n := by omega
  have hs : onSet L B (cap L e' (a-δ L b) w) := by
    apply unsign L (p+1)
    rw [show cap L e' (a-δ L b) w = cap L e' a w - cap L e' (δ L b) w from
      by rw [eq_sub_iff_add_eq,← cap_add,sub_add_cancel],smul_sub]
    convert h0 using 1
    abel
  have hv := delta_vanishes hb
  have hco : cocycle L A (a-δ L b) := by
    refine ⟨fun s hs => by simp [ha.1 s hs,hv s hs],?_⟩
    rw [delta_sub,ha.2,δ_squared,sub_zero]
  obtain ⟨c,hc',hδ,hcap⟩ := hk p q e' _ (restrict_cocycle h hco) hs
  refine ⟨c+b,fun s hs => by simp [hc' s hs,hb s hs],?_,u,hu,?_⟩
  · intro s hs'
    have E : δ L (c+b) s = δ L c s + δ L b s := by
      simp only [δ,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    rw [E,hδ s hs',Pi.sub_apply,sub_add_cancel]
  · rw [cap_add]
    convert onSet_sub he hcap using 1
    abel
end Reduction


theorem duality_of_fillings (M : PLManifold) [CompactSpace M] (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M) (hp : PLTriangulation (patches M.data.atlas) K h)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hc : relCycle (bd M) w) (hr : relZero (bd M) (w-z))
    (E : System.{0,v} M) {A B : Set M}
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M)
    (hk : kernelFilling E h A B w) (hd : blockFilling E h A B w)
    (p q : ℕ) (e : p+q=M.dim) :
    (∀ a : Co E p, flagCocycle h E A a →
      chains h (cap E e a w) ∧ cycle E B (cap E e a w) ∧
      (flagBounds h E B (cap E e a w) ↔ flagExact h E A a)) ∧
    ∀ y : Cn E q, chains h y → cycle E B y →
      ∃ a : Co E p, flagCocycle h E A a ∧ flagBounds h E B (y - cap E e a w) := by
  have hA : A = ∅ ∨ A = bd M := by tauto
  have ht : bd M ⊆ A ∨ bd M ⊆ B := by
    rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl Set.Subset.rfl
    · exact .inr Set.Subset.rfl
  constructor
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := descent M K hf h hp hw hc E hAB e a ha
    refine ⟨h1,h2,?_,h3⟩
    intro hbound
    cases p with
    | zero =>
      obtain rfl : q = M.dim := by omega
      exact injective_zero M K hf h hp hz hw hr E hAB e a ha hbound
    | succ p =>
      obtain ⟨a',ha',he⟩ := (comparison M K hf h hp E A hA _).2.2.2.1 _ ha
      obtain ⟨u,hu,hu'⟩ := hbound
      let m := (-1 : ℤ)^(p+1)
      have hmu : chains h (m • u) := by
        intro s hs
        change m • u s = 0
        rw [hu s hs,smul_zero]
      have H : onSet E B (d E q (m • u) - m • cap E e a' w) := by
        rw [map_zsmul,cap_agree E e hw he,← smul_sub,← neg_sub]
        intro s hs
        change m • (-(cap E e a w - d E q u) s) = 0
        rw [hu' s hs,neg_zero,smul_zero]
      obtain ⟨b,hb,hδ,_⟩ := fill_pair E ht hw hc hk hd (p := p) (q := q) (by omega)
        a' ha' _ hmu H
      exact ⟨b,fun s _ => hb s,fun s hs => (hδ s hs).trans (he s hs)⟩
  · intro y hy hcy
    cases q with
    | zero =>
      obtain rfl : p = M.dim := by omega
      exact surjective_last M K hf h hp hz hw hr E hAB e y hy
    | succ q =>
      have H : cocycle E A (0 : Co E (p+1)) := by
        refine ⟨fun _ _ => rfl,?_⟩
        funext s
        simp [δ]
      obtain ⟨b,hb,hδ,hb'⟩ := fill_pair E ht hw hc hk hd e _ H y hy
        (by rw [cap_zero,smul_zero,sub_zero]; exact hcy)
      exact ⟨b,⟨fun s _ => hb s,hδ⟩,hb'⟩

section Blocks
variable (h : Triangulation K X) (B : Set X)

/-- The filtration by cardinality of the least face, relative to B. -/
def filtered (r : ℕ) (y : Cn L n) :=
  ∀ t, ¬inside B t → (common h t).card < r → y t = 0

variable {L h B}

lemma filtered_boundary {r : ℕ} {y : Cn L (n+1)} (hy : filtered L h B r y) :
    filtered L h B r (d L n y) := by
  intro s hs hr
  rw [← DirectSum.sum_support_of y,map_sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun t ht => ?_
  change d L n (incl L t (y t)) s = 0
  rw [d_incl,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : s ≠ face i t := by
    rintro rfl
    exact (DFinsupp.mem_support_iff.mp ht) (hy t (fun H => hs fun u => H (faceInclusion i u))
      (lt_of_le_of_lt (Finset.card_le_card (common_face h t i)) hr))
  unfold incl insertCoeff
  rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ ne,smul_zero]

lemma rank_bound (M : PLManifold) {h : Triangulation K M} {s : S M n}
    (hs : simplex h s) : (common h s).card + n ≤ M.dim + 1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [common_eq_first hf (fun t => funext (he t))]
  have H : ∀ i : Fin (n+1), (f 0).card + i.val ≤ (f i).card := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hh := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i)))
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  exact (H (Fin.last n)).trans (dimension_bound M h (hK _).1)

variable (L h) (A B : Set X) (w : ZChain X n)

/-- Below top degree each upper interval has zero relative homology.
The input boundary has no component at the current rank. -/
def lowerBlocks : Prop :=
  ∀ p q, p+(q+1)=n → ∀ r, 0 < r → r ≤ p →
    ∀ y : Cn L (q+1), chains h y → filtered L h B r y →
      filtered L h B (r+1) (d L q y) →
      ∃ u : Cn L (q+2), chains h u ∧ filtered L h B r u ∧
        ∀ t, ¬inside B t → (common h t).card = r → d L (q+1) u t = y t

/-- At top degree the transported fundamental blocks generate the cycles
of each upper interval. No bounding witness occurs at this degree. -/
def topBlocks : Prop :=
  ∀ p q (e : p+(q+1)=n) (y : Cn L (q+1)), chains h y →
    filtered L h B (p+1) y → filtered L h B (p+2) (d L q y) →
    ∃ b : Co L p, vanishes L A b ∧ ∀ t, ¬inside B t →
      (common h t).card = p+1 → cap L e b w t = y t

theorem blockFilling_of_layers (M : PLManifold) (h : Triangulation K M)
    (E : System.{0,v} M) (A B : Set M) {w : ZChain M M.dim} (hw : oriented h w)
    (lo : lowerBlocks (n := M.dim) E h B) (hi : topBlocks E h A B w) :
    blockFilling E h A B w := by
  intro p q e y hy H
  obtain ⟨a,_,ha⟩ := H
  have hd : filtered E h B (p+2) (d E q y) := by
    intro t ht hr
    have h0 := ha t ht
    have hz : cap E (p := p+1) (q := q) (by omega) a w t = 0 := by
      by_contra hn
      have := block_support E (p := p+1) (q := q) (by omega) a hw t hn
      omega
    rw [DFinsupp.sub_apply,DFinsupp.smul_apply,hz,smul_zero,sub_zero] at h0
    exact h0
  have H (r : ℕ) (hr : r ≤ p) : ∃ u : Cn E (q+2), chains h u ∧
      filtered E h B (r+1) (y - d E (q+1) u) := by
    induction r with
    | zero =>
      refine ⟨0,fun _ _ => rfl,?_⟩
      rw [map_zero,sub_zero]
      intro t _ ht
      exact hy t (fun hs => (Finset.card_pos.mpr (simplex_small hs)).not_ge (by omega))
    | succ r ih =>
      obtain ⟨u,hu,hu'⟩ := ih (by omega)
      have hch : chains h (y-d E (q+1) u) := by
        intro t ht
        rw [DFinsupp.sub_apply,hy t ht,chains_boundary hu t ht,sub_zero]
      have hcy : filtered E h B (r+2) (d E q (y-d E (q+1) u)) := by
        rw [map_sub,d_squared,sub_zero]
        exact fun t ht hlt => hd t ht (by omega)
      obtain ⟨v,hv,hv',he⟩ := lo p q e (r+1) (by omega) hr _ hch hu' hcy
      refine ⟨u+v,chains_add hu hv,?_⟩
      rw [map_add,← sub_sub]
      intro t ht hlt
      rw [DFinsupp.sub_apply]
      by_cases hlt' : (common h t).card < r+1
      · rw [hu' t ht hlt',filtered_boundary hv' t ht hlt',sub_zero]
      · rw [he t ht (by omega),sub_self]
  obtain ⟨u,hu,hu'⟩ := H p le_rfl
  have hch : chains h (y-d E (q+1) u) := by
    intro t ht
    rw [DFinsupp.sub_apply,hy t ht,chains_boundary hu t ht,sub_zero]
  obtain ⟨b,hb,he⟩ := hi p q e _ hch hu' (by rw [map_sub,d_squared,sub_zero]; exact hd)
  refine ⟨b,hb,u,hu,?_⟩
  rw [sub_right_comm]
  intro t ht
  rw [DFinsupp.sub_apply]
  by_cases hr : (common h t).card = p+1
  · rw [he t ht hr,sub_self]
  have hz : cap E e b w t = 0 := by
    by_contra hn
    exact hr (block_support E e b hw t hn)
  rw [hz,sub_zero]
  by_cases hs : simplex h t
  · have := rank_bound M hs
    exact hu' t ht (by omega)
  exact hch t hs
end Blocks

section Fronts
variable (h : Triangulation K X)

def lastFace (s : S X n) := common h (interval s n 0 (by omega))

lemma lastFace_eq {s : S X n} {f : Fin (n+1) → Finset V}
    (hf : StrictMono f) (he : ∀ u, (h.symm (eval s u)).val = blend f u) :
    lastFace h s = f (Fin.last n) :=
  common_interval hf he n 0 (by omega)

lemma lastFace_bounds (M : PLManifold) (h : Triangulation K M) {s : S M n}
    (hs : simplex h s) :
    n+1 ≤ (lastFace h s).card ∧ (lastFace h s).card ≤ M.dim+1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [lastFace_eq h hf (fun u => funext (he u))]
  have H : ∀ i : Fin (n+1), i.val+1 ≤ (f i).card := by
    intro i
    induction i using Fin.induction with
    | zero => exact Finset.card_pos.mpr (hK 0).2
    | succ i ih =>
      have hh := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i)))
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  exact ⟨H (Fin.last n),dimension_bound M h (hK _).1⟩

lemma lastFace_face {s : S X (n+1)} (hs : simplex h s) (i : Fin (n+2)) :
    lastFace h (face i s) ⊆ lastFace h s := by
  obtain ⟨f,hf,_,he⟩ := hs
  have H (u) : (h.symm (eval (face i s) u)).val = blend (f ∘ i.succAbove) u := by
    change (h.symm (eval s (faceInclusion i u))).val = _
    rw [show (h.symm (eval s (faceInclusion i u))).val = blend f (faceInclusion i u)
      from funext (he _)]
    exact blend_face f i u
  rw [lastFace_eq h (hf.comp (Fin.strictMono_succAbove i)) H,
    lastFace_eq h hf (fun u => funext (he u))]
  exact hf.monotone (Fin.le_last _)

lemma front_rank (e : p+q=n) {s : S X n} (hs : flag h s) :
    (lastFace h (front e s)).card = p+1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  have hm : StrictMono (fun j : Fin (p+1) => f ⟨0+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  rw [lastFace_eq h hm (interval_blend (h := h) (s := s) (f := f)
    (fun u => funext (he u)) 0 p (by omega))]
  simp only [(hK _).2,Fin.val_last,zero_add]

lemma cap_vanishes (e : p+q=n) {w : ZChain X n} (hw : oriented h w) (a : Co L p)
    (ha : ∀ t, simplex h t → (lastFace h t).card = p+1 → a t = 0) :
    cap L e a w = 0 := by
  unfold cap Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have H := (hw.1 s).mp hs
  change w s • term L e a s = 0
  unfold term
  rw [ha _ (((FlagComparison.closure h).2 e s H).1) (front_rank h e H),
    map_zero,map_zero,smul_zero]

variable (A B : Set X) (w : ZChain X n)

/-- Relative cohomology of flags ending at one rank. In the lowest possible
rank the zero cap coefficient is needed to kill the top cohomology. -/
def frontStep : Prop :=
  ∀ p q (e : p+1+q=n) r, p+2 ≤ r → r ≤ n+1 →
    ∀ a : Co L (p+1), flagCocycle h L A a → onSet L B (cap L e a w) →
    (∀ t, simplex h t → (lastFace h t).card < r → a t = 0) →
    ∃ b : Co L p, vanishes L A b ∧
      (∀ t, simplex h t → (lastFace h t).card < r → b t = 0) ∧
      ∀ t, simplex h t → (lastFace h t).card = r → δ L b t = a t

theorem kernelFilling_of_layers (M : PLManifold) (h : Triangulation K M)
    (E : System.{0,v} M) (A B : Set M) {w : ZChain M M.dim} (hw : oriented h w)
    {T : Set M} (hT : T ⊆ A ∨ T ⊆ B) (hcy : relCycle T w)
    (step : frontStep E h A B w) : kernelFilling E h A B w := by
  intro p q e a ha hc
  have H (r : ℕ) (hr : r ≤ M.dim+2) : ∃ b : Co E p, vanishes E A b ∧
      cap E (q := q+1) (by omega) b w = 0 ∧
      ∀ t, simplex h t → (lastFace h t).card < r → δ E b t = a t := by
    by_cases hlow : r ≤ p+2
    · refine ⟨0,fun _ _ => rfl,cap_zero _ _ _,fun t ht hlt => ?_⟩
      have := lastFace_bounds M h ht
      omega
    induction r with
    | zero => omega
    | succ r ih =>
      have hprev : ∃ b : Co E p, vanishes E A b ∧
          cap E (q := q+1) (by omega) b w = 0 ∧
          ∀ t, simplex h t → (lastFace h t).card < r → δ E b t = a t := by
        by_cases hle : r ≤ p+2
        · refine ⟨0,fun _ _ => rfl,cap_zero _ _ _,fun t ht hlt => ?_⟩
          have := lastFace_bounds M h ht
          omega
        exact ih (by omega) hle
      obtain ⟨b,hb,hcap,he⟩ := hprev
      have hco : flagCocycle h E A (a - δ E b) := by
        refine ⟨fun s hs hi => by simp [ha.1 s hs hi,delta_vanishes hb s hi],?_⟩
        intro s hs
        rw [delta_sub,δ_squared,sub_zero,ha.2 _ hs]
      have hnew : onSet E B (cap E e (a-δ E b) w) := by
        rw [show cap E e (a-δ E b) w = cap E e a w - cap E e (δ E b) w by
          rw [eq_sub_iff_add_eq,← cap_add,sub_add_cancel]]
        apply onSet_sub hc
        apply unsign E (p+1)
        have hi := flag_incidence E hT
          (q := q) (by omega) b (fun s _ => hb s) hw hcy
        rw [hcap,map_zero,zero_sub] at hi
        intro s hs
        exact neg_eq_zero.mp (hi s hs)
      obtain ⟨c,hc',hl,hδ⟩ := step p q e r (by omega) (by omega) _ hco hnew
        (fun s hs hlt => by rw [Pi.sub_apply,he s hs hlt,sub_self])
      refine ⟨c+b,fun s hs => by simp [hc' s hs,hb s hs],?_,?_⟩
      · rw [cap_add,hcap,add_zero]
        exact cap_vanishes E h _ hw c (fun s hs hcard => hl s hs (by omega))
      · intro s hs hlt
        have D : δ E (c+b) s = δ E c s + δ E b s := by
          simp only [δ,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
        rw [D]
        by_cases hs' : (lastFace h s).card < r
        · have Z : δ E c s = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hlt' := Finset.card_le_card (lastFace_face h hs i)
            rw [hl _ (simplex_face hs i) (by omega),map_zero,smul_zero]
          rw [Z,zero_add,he _ hs hs']
        rw [hδ s hs (by omega),Pi.sub_apply,sub_add_cancel]
  obtain ⟨b,hb,hcap,he⟩ := H (M.dim+2) le_rfl
  refine ⟨b,hb,fun t ht => he t ht (Nat.lt_succ_of_le (lastFace_bounds M h ht).2),?_⟩
  rw [hcap]
  exact fun _ _ => rfl
end Fronts

/-- Assembly from the three remaining local calculations. -/
theorem duality_of_local
    (localProofs : ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
      K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
      ∀ z : ZChain M M.dim, fundamental (bd M) z →
      ∀ w : ZChain M M.dim, oriented h w → relCycle (bd M) w → relZero (bd M) (w-z) →
      ∀ (L : System.{0,v} M) (A B : Set M),
      (A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) →
      frontStep L h A B w ∧ lowerBlocks (n := M.dim) L h B ∧ topBlocks L h A B w) :
    statement.{v} := by
  intro M _ V K hf h hp z hz w hw hc hr E A B hAB
  obtain ⟨hs,lo,hi⟩ := localProofs M K hf h hp z hz w hw hc hr E A B hAB
  have ht : bd M ⊆ A ∨ bd M ⊆ B := by
    rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl Set.Subset.rfl
    · exact .inr Set.Subset.rfl
  exact duality_of_fillings M K hf h hp hz hw hc hr E hAB
    (kernelFilling_of_layers M h E A B hw ht hc hs)
    (blockFilling_of_layers M h E A B hw lo hi)


section Localization
variable {A B : Set X} {w : ZChain X n}

lemma middle_face (e : p+q=n) {s : S X n} (hs : flag h s) :
    lastFace h (front e s) = common h (back e s) := by
  obtain ⟨f,hf,_,he⟩ := hs
  have hm : StrictMono (fun j : Fin (p+1) => f ⟨0+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  rw [lastFace_eq h hm (interval_blend (h := h) (s := s) (f := f)
    (fun u => funext (he u)) 0 p (by omega))]
  unfold back
  rw [common_interval hf (fun u => funext (he u)) p q e.le]
  simp

lemma cap_at_face (e : p+q=n) (hw : oriented h w) (t : S X q) {a b : Co L p}
    (he : ∀ s, simplex h s → lastFace h s = common h t → a s = b s) :
    cap L e a w t = cap L e b w t := by
  let P := DirectSum.component ℤ (S X q) (fun i => L.F (pt i)) t
  change P (∑ s ∈ w.support, w s • term L e a s) =
    P (∑ s ∈ w.support, w s • term L e b s)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_zsmul,map_zsmul]
  by_cases H : t = back e s
  · have hf := (hw.1 s).mp hs
    have hmid := (middle_face e hf).trans (congrArg (common h) H.symm)
    unfold term
    rw [he _ (((FlagComparison.closure h).2 e s hf).1) hmid]
  · have Z (c : Co L p) : P (term L e c s) = 0 := DirectSum.of_eq_of_ne _ _ _ H
    rw [Z,Z]

lemma lastFace_mem {s : S X n} (hs : simplex h s) : lastFace h s ∈ K.faces := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [lastFace_eq h hf (fun u => funext (he u))]
  exact (hK _).1

lemma common_mem {s : S X n} (hs : simplex h s) : common h s ∈ K.faces := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [common_eq_first hf (fun u => funext (he u))]
  exact (hK _).1

/-- Only the cochain at the final face and its proper subfaces enters δ. -/
lemma delta_at_face {a b : Co L n} {s : S X (n+1)} (hs : simplex h s)
    (he : ∀ t, simplex h t → lastFace h t ⊆ lastFace h s → a t = b t) :
    δ L a s = δ L b s := by
  unfold δ
  exact Finset.sum_congr rfl fun i _ => by
    rw [he _ (simplex_face hs i) (lastFace_face h hs i)]

lemma patch_fronts (r : ℕ) (a : Co L (n+1))
    (H : ∀ F ∈ K.faces, F.card = r → ∃ b : Co L n, vanishes L A b ∧
      (∀ t, simplex h t → lastFace h t ⊂ F → b t = 0) ∧
      ∀ t, simplex h t → lastFace h t = F → δ L b t = a t) :
    ∃ b : Co L n, vanishes L A b ∧
      (∀ t, simplex h t → (lastFace h t).card < r → b t = 0) ∧
      ∀ t, simplex h t → (lastFace h t).card = r → δ L b t = a t := by
  let b : Co L n := fun t =>
    if ht : lastFace h t ∈ K.faces ∧ (lastFace h t).card = r
    then (H _ ht.1 ht.2).choose t else 0
  refine ⟨b,?_,?_,?_⟩
  · intro t ht
    unfold b
    split
    · rename_i hh
      exact (H _ hh.1 hh.2).choose_spec.1 t ht
    · rfl
  · intro t _ ht
    exact dite_eq_right (fun hh => ht.ne hh.2)
  · intro t ht hr
    have hF := lastFace_mem ht
    refine (delta_at_face L ht (b := (H _ hF hr).choose) ?_).trans
      ((H _ hF hr).choose_spec.2.2 t ht rfl)
    intro u hu hsub
    by_cases he : lastFace h u = lastFace h t
    · have E : ∀ F : Finset V, ∀ h1 : F ∈ K.faces, ∀ h2 : F.card = r,
          lastFace h u = F → b u = (H F h1 h2).choose u := by
        rintro _ h1 h2 rfl
        exact dite_eq_left ⟨h1,h2⟩
      exact E _ hF hr he
    · have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,he⟩
      rw [(H _ hF hr).choose_spec.2.1 u hu hlt]
      exact dite_eq_right (fun hh => (Finset.card_lt_card hlt).ne (hh.2.trans hr.symm))

lemma patch_top (e : p+q=n) (hw : oriented h w) (y : Cn L q) (hy : chains h y)
    (H : ∀ F ∈ K.faces, F.card = p+1 → ∃ b : Co L p, vanishes L A b ∧
      ∀ t, ¬inside B t → common h t = F → cap L e b w t = y t) :
    ∃ b : Co L p, vanishes L A b ∧ ∀ t, ¬inside B t →
      (common h t).card = p+1 → cap L e b w t = y t := by
  let b : Co L p := fun t =>
    if ht : lastFace h t ∈ K.faces ∧ (lastFace h t).card = p+1
    then (H _ ht.1 ht.2).choose t else 0
  refine ⟨b,?_,?_⟩
  · intro t ht
    unfold b
    split
    · rename_i hh
      exact (H _ hh.1 hh.2).choose_spec.1 t ht
    · rfl
  intro t ht hr
  by_cases hs : simplex h t
  · have hF := common_mem hs
    refine (cap_at_face L e hw t (b := (H _ hF hr).choose) ?_).trans
      ((H _ hF hr).choose_spec.2 t ht rfl)
    intro u _ he
    have E : ∀ F : Finset V, ∀ h1 : F ∈ K.faces, ∀ h2 : F.card = p+1,
        lastFace h u = F → b u = (H F h1 h2).choose u := by
      rintro _ h1 h2 rfl
      exact dite_eq_left ⟨h1,h2⟩
    exact E _ hF hr he
  rw [hy t hs,cap_chains L e b hw t hs]

lemma boundary_lower_zero {s : S X n} {y : Cn L (n+1)}
    (hs : ¬inside B s) (hy : ∀ t, ¬inside B t → common h t ⊆ common h s → y t = 0) :
    d L n y s = 0 := by
  rw [← DirectSum.sum_support_of y,map_sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun t ht => ?_
  change d L n (incl L t (y t)) s = 0
  rw [d_incl,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : s ≠ face i t := by
    rintro rfl
    exact (DFinsupp.mem_support_iff.mp ht) (hy t (fun H => hs fun u => H (faceInclusion i u))
      (common_face h t i))
  unfold incl insertCoeff
  rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ ne,smul_zero]

lemma patch_lower (hf : K.faces.Finite) (r : ℕ) (y : Cn L n) (hy : chains h y)
    (H : ∀ F ∈ K.faces, F.card = r → ∃ u : Cn L (n+1), chains h u ∧
      (∀ t, ¬inside B t → common h t ≠ F → u t = 0) ∧
      ∀ t, ¬inside B t → common h t = F → d L n u t = y t) :
    ∃ u : Cn L (n+1), chains h u ∧ filtered L h B r u ∧
      ∀ t, ¬inside B t → (common h t).card = r → d L n u t = y t := by
  let I := hf.toFinset.filter fun F => F.card = r
  have mem (F) : F ∈ I ↔ F ∈ K.faces ∧ F.card = r := by simp [I]
  let u (F) := if hi : F ∈ I then (H F ((mem F).mp hi).1 ((mem F).mp hi).2).choose else 0
  have hu (F) (hi : F ∈ I) : chains h (u F) ∧
      (∀ t, ¬inside B t → common h t ≠ F → u F t = 0) ∧
      ∀ t, ¬inside B t → common h t = F → d L n (u F) t = y t := by
    unfold u
    rw [dite_eq_left hi]
    exact (H F ((mem F).mp hi).1 ((mem F).mp hi).2).choose_spec
  have hch : chains h (∑ F ∈ I, u F) := by
    intro s hs
    rw [DFinsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun F hi => (hu F hi).1 s hs
  refine ⟨_,hch,?_,?_⟩
  · intro s hs hlt
    rw [DFinsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun F hi => (hu F hi).2.1 s hs
      (fun he => hlt.ne ((congrArg Finset.card he).trans ((mem F).mp hi).2))
  intro t ht hr
  by_cases hs : simplex h t
  · have hm := (mem _).mpr ⟨common_mem hs,hr⟩
    rw [map_sum,DFinsupp.finsetSum_apply,Finset.sum_eq_single_of_mem (common h t) hm]
    · exact (hu _ hm).2.2 t ht rfl
    intro F hi hn
    apply boundary_lower_zero L (h := h) ht
    intro s hs hsub
    apply (hu _ hi).2.1 s hs
    intro he
    apply hn
    rw [he] at hsub
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hr,((mem F).mp hi).2])
  rw [hy t hs,chains_boundary hch t hs]

end Localization

section Nodes
variable (h : Triangulation K X)

def nodes (s : S X n) : Finset (Finset V) :=
  Finset.univ.image fun i : Fin (n+1) => common h (interval s i.val 0 (by omega))

lemma nodes_eq {s : S X n} {f : Fin (n+1) → Finset V}
    (hf : StrictMono f) (he : ∀ u, (h.symm (eval s u)).val = blend f u) :
    nodes h s = Finset.univ.image f := by
  apply Finset.image_congr
  intro i _
  exact common_interval hf he i.val 0 (by omega)

variable {h}
lemma nodes_card {s : S X n} (hs : simplex h s) : (nodes h s).card = n+1 := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [nodes_eq h hf (fun t => funext (he t)),Finset.card_image_of_injective _ hf.injective]
  simp

lemma node_data {s : S X n} (hs : simplex h s) {G : Finset V} (hg : G ∈ nodes h s) :
    G ∈ K.faces ∧ G.Nonempty ∧ G ⊆ lastFace h s := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [nodes_eq h hf (fun t => funext (he t))] at hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [lastFace_eq h hf (fun t => funext (he t))]
  exact ⟨(hK i).1,(hK i).2,hf.monotone (Fin.le_last _)⟩

lemma last_node (h : Triangulation K X) (s : S X n) : lastFace h s ∈ nodes h s :=
  Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,rfl⟩

lemma nodes_linear {s : S X n} (hs : simplex h s) {G H : Finset V}
    (hg : G ∈ nodes h s) (hh : H ∈ nodes h s) : G ⊆ H ∨ H ⊆ G := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [nodes_eq h hf (fun t => funext (he t))] at hg hh
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  exact (le_total i j).imp (fun h => hf.monotone h) (fun h => hf.monotone h)

lemma nodes_inj {s t : S X n} (hs : simplex h s) (ht : simplex h t)
    (H : nodes h s = nodes h t) : s = t := by
  obtain ⟨f,hf,_,he⟩ := hs
  obtain ⟨g,hg,_,he'⟩ := ht
  rw [nodes_eq h hf (fun t => funext (he t)),nodes_eq h hg (fun t => funext (he' t))] at H
  have hfg : f = g := by
    rw [← hf.range_inj_of_wellFoundedLT hg]
    simpa using congrArg (fun T : Finset (Finset V) => (T : Set (Finset V))) H
  subst g
  apply (simplexEquiv (TopCat.of X) n).injective
  ext u
  apply h.symm.injective
  exact Subtype.ext (funext fun v => (he u v).trans (he' u v).symm)

def nodeAt (h : Triangulation K X) (s : S X n) (i : Fin (n+1)) :=
  common h (interval s i.val 0 (by omega))

lemma nodeAt_inj {s : S X n} (hs : simplex h s) : Function.Injective (nodeAt h s) := by
  obtain ⟨f,hf,_,he⟩ := hs
  have E : nodeAt h s = f := funext fun i =>
    common_interval hf (fun t => funext (he t)) i.val 0 (by omega)
  rw [E]
  exact hf.injective

lemma nodes_face {s : S X (n+1)} (hs : simplex h s) (i : Fin (n+2)) :
    nodes h (face i s) = (nodes h s).erase (nodeAt h s i) := by
  obtain ⟨f,hf,_,he⟩ := hs
  have H (u) : (h.symm (eval (face i s) u)).val = blend (f ∘ i.succAbove) u := by
    change (h.symm (eval s (faceInclusion i u))).val = _
    rw [show (h.symm (eval s (faceInclusion i u))).val = blend f (faceInclusion i u)
      from funext (he _)]
    exact blend_face f i u
  have E : nodeAt h s i = f i :=
    common_interval hf (fun t => funext (he t)) i.val 0 (by omega)
  rw [nodes_eq h (hf.comp (Fin.strictMono_succAbove i)) H,
    nodes_eq h hf (fun u => funext (he u)),E]
  ext G
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_erase,Function.comp_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun h => i.succAbove_ne j (hf.injective h),_,rfl⟩
  · rintro ⟨hne,j,rfl⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => hne (congrArg f e))
    exact ⟨k,rfl⟩

lemma realize_nodes (h : Triangulation K X) (T : Finset (Finset V))
    (hc : T.card = n+1) (hk : ∀ G ∈ T, G ∈ K.faces ∧ G.Nonempty)
    (hl : ∀ G ∈ T, ∀ H ∈ T, G ⊆ H ∨ H ⊆ G) :
    ∃ s : S X n, simplex h s ∧ nodes h s = T := by
  let R := T.image Finset.card
  have hi : Set.InjOn Finset.card (T : Set (Finset V)) := by
    intro G hG H hH e
    rcases hl G hG H hH with h'|h'
    · exact Finset.eq_of_subset_of_card_le h' e.ge
    · exact (Finset.eq_of_subset_of_card_le h' e.le).symm
  have hr : R.card = n+1 := (Finset.card_image_iff.mpr hi).trans hc
  have H (i : Fin (n+1)) : ∃ G ∈ T, G.card = R.orderEmbOfFin hr i :=
    Finset.mem_image.mp (R.orderEmbOfFin_mem hr i)
  choose f hm he using H
  have hf : StrictMono f := by
    intro i j hij
    have lt : (f i).card < (f j).card := by rw [he,he]; exact (R.orderEmbOfFin hr).strictMono hij
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨(hl _ (hm i) _ (hm j)).resolve_right (fun h => lt.not_ge (Finset.card_le_card h)),
        fun e => lt.ne (congrArg Finset.card e)⟩
  have hK (i) := hk _ (hm i)
  have hreal : realizable K f := by
    intro t
    let a := f (Fin.last n)
    have sub (i) : f i ⊆ a := hf.monotone (Fin.le_last i)
    refine mem_iUnion₂.mpr ⟨a,(hK _).1,fun v => ?_,fun v hv => ?_,?_⟩
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (t.nonneg i) (bary_nonneg _ _)
    · apply Finset.sum_eq_zero
      intro i _
      simp [bary,show v ∉ f i from fun e => hv (sub i e)]
    · unfold blend
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl ?_) t.total_of_fintype
      intro i _
      rw [← Finset.mul_sum,← Finset.sum_subset (sub i) (fun v _ hv => by simp [bary,hv]),
        (bary_mem (hK i).2).2.2,mul_one]
  refine ⟨flagSimplex h f hreal,⟨f,hf,hK,fun t v => congrFun (flagSimplex_eval h f hreal t) v⟩,?_⟩
  rw [nodes_eq h hf (flagSimplex_eval h f hreal)]
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun i _ => hm i
  rw [Finset.card_image_of_injective _ hf.injective,hc]
  simp

lemma node_mem (h : Triangulation K X) (s : S X n) (i : Fin (n+1)) :
    nodeAt h s i ∈ nodes h s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma node_index {s : S X n} {G : Finset V} (hg : G ∈ nodes h s) :
    ∃ i, nodeAt h s i = G := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hg
  exact ⟨i,hi⟩

lemma join_node {s : S X n} (hs : simplex h s) {J : Finset V} (hj : J ∉ nodes h s)
    (hk : J ∈ K.faces) (hn : J.Nonempty)
    (hl : ∀ G ∈ nodes h s, G ⊆ J ∨ J ⊆ G) :
    ∃ t : S X (n+1), simplex h t ∧ ∃ i, nodeAt h t i = J ∧ face i t = s := by
  have H : (insert J (nodes h s)).card = n+2 := by
    rw [Finset.card_insert_of_notMem hj,nodes_card hs]
  obtain ⟨t,ht,he⟩ := realize_nodes h _ H (by
    intro G hG
    rcases Finset.mem_insert.mp hG with rfl|hG
    · exact ⟨hk,hn⟩
    · exact ⟨(node_data hs hG).1,(node_data hs hG).2.1⟩) (by
    intro G hG R hR
    rcases Finset.mem_insert.mp hG with eG|hg <;>
      rcases Finset.mem_insert.mp hR with eR|hr
    · subst G R; exact .inl Finset.Subset.rfl
    · subst G; exact (hl _ hr).symm
    · subst R; exact hl _ hg
    · exact nodes_linear hs hg hr)
  obtain ⟨i,hi⟩ := node_index (show J ∈ nodes h t by rw [he]; simp)
  refine ⟨t,ht,i,hi,nodes_inj (simplex_face ht i) hs ?_⟩
  rw [nodes_face ht,he,hi,Finset.erase_insert hj]

lemma insert_face_nodes {s : S X (n+1)} (hs : simplex h s) (i : Fin (n+2)) :
    insert (nodeAt h s i) (nodes h (face i s)) = nodes h s := by
  rw [nodes_face hs,Finset.insert_erase (node_mem h s i)]

lemma marked_unique {s t : S X (n+1)} (hs : simplex h s) (ht : simplex h t)
    {i j : Fin (n+2)} (hij : nodeAt h s i = nodeAt h t j) (he : face i s = face j t) :
    s = t ∧ i = j := by
  have H := insert_face_nodes hs i
  rw [hij,he,insert_face_nodes ht] at H
  obtain rfl := nodes_inj ht hs H
  exact ⟨rfl,nodeAt_inj ht hij⟩

end Nodes

section Match
variable {L} {F J : Finset V} {P Q : Finset (Finset V) → Prop}

def row (L : System.{0,v} X) (a : Co L n) (s : S X (n+1)) (i : Fin (n+2)) :=
  (-1 : ℤ)^i.val • (edge L s i).symm (a (face i s))

lemma row_zero (a : Co L n) (s : S X (n+1)) (i : Fin (n+2))
    (ha : a (face i s) = 0) : row L a s i = 0 := by
  simp [row,ha]

lemma row_only (a : Co L n) (s : S X (n+1)) (i : Fin (n+2))
    (ha : ∀ j, j ≠ i → a (face j s) = 0) : δ L a s = row L a s i :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hn => row_zero a s j (ha j hn)

lemma row_injective (a : Co L n) (s : S X (n+1)) (i : Fin (n+2))
    (ha : row L a s i = 0) : a (face i s) = 0 := by
  have E := congrArg (fun x : L.F (pt s) => (-1 : ℤ)^i.val • x) ha
  have h1 : (-1 : ℤ)^i.val * (-1 : ℤ)^i.val = 1 := by rw [← mul_pow]; simp
  simpa [row,smul_smul,h1] using E

lemma match_rows (h : Triangulation K X) (J : Finset V) (a : Co L (n+1)) :
    ∃ b : Co L n, ∀ s, simplex h s → ∀ i, nodeAt h s i = J → row L b s i = a s := by
  let M (t : S X n) := ∃ s : S X (n+1), simplex h s ∧
    ∃ i, nodeAt h s i = J ∧ face i s = t
  have H (t : S X n) : ∃ b : Co L n, ∀ s, simplex h s → ∀ i,
      nodeAt h s i = J → face i s = t → row L b s i = a s := by
    by_cases hm : M t
    · obtain ⟨s,hs,i,hi,rfl⟩ := hm
      let b : Co L n := Pi.single (face i s) (edge L s i ((-1 : ℤ)^i.val • a s))
      refine ⟨b,?_⟩
      intro u hu j hj he
      obtain ⟨rfl,rfl⟩ := marked_unique hu hs (hj.trans hi.symm) he
      have h1 : (-1 : ℤ)^j.val * (-1 : ℤ)^j.val = 1 := by rw [← mul_pow]; simp
      unfold row b
      rw [Pi.single_eq_same,AddEquiv.symm_apply_apply,smul_smul,h1,one_smul]
    exact ⟨0,fun s hs i hi he => (hm ⟨s,hs,i,hi,he⟩).elim⟩
  choose b hb using H
  exact ⟨fun t => b t t,fun s hs i hi => hb _ s hs i hi rfl⟩

def marked (R : Finset V → Prop) (T : Finset (Finset V)) := ∃ G ∈ T, R G

lemma marked_mono (R : Finset V → Prop) : Monotone (marked R) := by
  rintro _ _ hs ⟨G,hG,h⟩
  exact ⟨G,hs hG,h⟩

def focus (h : Triangulation K X) (U : Finset V → Prop)
    (S' : Co L n → Prop) (P : Finset (Finset V) → Prop) :=
  ∃ a, S' a ∧ ∀ s, simplex h s → U (lastFace h s) → ¬P (nodes h s) → a s = 0

variable {U R : Finset V → Prop} {S' : Co L n → Prop}

/-- Stability of an allowed family of representatives under elementary changes. -/
def stable (h : Triangulation K X) (R : Finset V → Prop) {k : ℕ} : (Co L k → Prop) → Prop :=
  Nat.casesOn (motive := fun i => (Co L i → Prop) → Prop) k (fun _ => True)
    (fun m U => ∀ a, U a → ∀ b : Co L m, (∀ t, ¬marked R (nodes h t) → b t = 0) →
      U (a - δ L b))

lemma focus.weaken (hp : focus h U S' P)
    (imp : ∀ s : S X n, simplex h s → U (lastFace h s) → P (nodes h s) → Q (nodes h s)) :
    focus h U S' Q := by
  obtain ⟨b,hb,H⟩ := hp
  exact ⟨b,hb,fun s hs hF hq => H s hs hF (fun h => hq (imp s hs hF h))⟩

lemma reduce_cone (hU : ∀ G H, G ⊆ H → U H → U G)
    (hst : stable h R S') (hp : focus h U S' P) (hP : Monotone P) (hQ : Monotone Q)
    (ha : ∀ a, S' a → ∀ s, simplex h s → ¬Q (nodes h s) → δ L a s = 0)
    (hF : ∀ T, P T → marked R T) (hJ : J ∈ K.faces) (hJF : U J) (hne : J.Nonempty)
    (hd : ¬R J)
    (cone : ∀ s : S X n, simplex h s → U (lastFace h s) →
      P (nodes h s) → ¬Q (nodes h s) →
      P ((nodes h s).erase J) ∧ ¬Q (insert J (nodes h s)) ∧
      ∀ G ∈ nodes h s, G ⊆ J ∨ J ⊆ G) :
    focus h U S' Q := by
  obtain ⟨c,hc,H⟩ := hp
  have partialResult : ∃ d' : Co L n, S' d' ∧ ∀ s, simplex h s → U (lastFace h s) →
      ¬ Q (nodes h s) → (P (nodes h s) → J ∈ nodes h s) → d' s = 0 := by
    cases n with
    | zero =>
      refine ⟨c,hc,fun s hs hf hq hj => H s hs hf ?_⟩
      intro hps
      obtain ⟨G,hG,hRG⟩ := hF _ hps
      have e := Finset.card_eq_one.mp (nodes_card hs)
      obtain ⟨Z,hz⟩ := e
      have he := hj hps
      rw [hz,Finset.mem_singleton] at he hG
      exact hd ((hG.trans he.symm) ▸ hRG)
    | succ n =>
      obtain ⟨u,hu⟩ := match_rows h J c
      let v : Co L n := fun t => if P (nodes h t) ∧ J ∉ nodes h t then u t else 0
      let d' := c - δ L v
      have off (t : S X n) (ht : J ∈ nodes h t) : v t = 0 :=
        ite_eq_right (fun e => e.2 ht)
      have kill (s : S X (n+1)) (hs : simplex h s) (hf : U (lastFace h s))
          (hq : ¬ Q (nodes h s)) (hj : P (nodes h s) → J ∈ nodes h s) : d' s = 0 := by
        change c s - δ L v s = 0
        by_cases Hs : P (nodes h s)
        · obtain ⟨i,hi⟩ := node_index (hj Hs)
          have hv : v (face i s) = u (face i s) := by
            apply ite_eq_left
            rw [nodes_face hs,hi]
            exact ⟨(cone s hs hf Hs hq).1,Finset.notMem_erase _ _⟩
          have hz (j) (hn : j ≠ i) : v (face j s) = 0 := by
            apply off
            rw [nodes_face hs]
            exact Finset.mem_erase.mpr ⟨fun e => hn (nodeAt_inj hs (e.symm.trans hi.symm)),hj Hs⟩
          rw [row_only v s i hz]
          have E : row L v s i = row L u s i := by unfold row; rw [hv]
          rw [E,hu s hs i hi,sub_self]
        · have hv : δ L v s = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            apply row_zero
            apply ite_eq_right
            rw [nodes_face hs]
            exact fun e => Hs (hP (Finset.erase_subset _ _) e.1)
          rw [hv,sub_zero]
          exact H s hs hf Hs

      refine ⟨d',hst c hc v ?_,kill⟩
      exact fun t ht => ite_eq_right (fun e => ht (hF _ e.1))
  obtain ⟨d',hd',kill⟩ := partialResult
  refine ⟨d',hd',?_⟩
  intro s hs hf hq
  by_cases Hs : P (nodes h s) ∧ J ∉ nodes h s
  · obtain ⟨_,Hq,Hl⟩ := cone s hs hf Hs.1 hq
    obtain ⟨t,ht,i,hi,rfl⟩ := join_node hs Hs.2 hJ hne Hl
    have htF : U (lastFace h t) := by
      have hm := last_node h t
      rw [← insert_face_nodes ht i,hi] at hm
      rcases Finset.mem_insert.mp hm with he|hm
      · rw [he]; exact hJF
      exact hU _ _ (node_data hs hm).2.2 hf
    rw [← hi,insert_face_nodes ht i] at Hq
    have hz (j) (hn : j ≠ i) : d' (face j t) = 0 := by
      apply kill _ (simplex_face ht j) (hU _ _ (lastFace_face h ht j) htF)
      · rw [nodes_face ht]
        exact fun he => Hq (hQ (Finset.erase_subset _ _) he)
      intro _
      rw [nodes_face ht,← hi]
      exact Finset.mem_erase.mpr ⟨fun e => hn (nodeAt_inj ht e.symm),node_mem h t i⟩
    apply row_injective d' t i
    rw [← row_only d' t i hz,ha _ hd' _ ht Hq]
  exact kill s hs hf hq (fun h => Classical.byContradiction fun hn => Hs ⟨h,hn⟩)

/-- Process the possible first faces containing v in decreasing order. -/
lemma advance_focus (hU : ∀ G H, G ⊆ H → U H → U G)
    (T₀ : Finset (Finset V)) (hT : ∀ G, G ∈ T₀ ↔ U G ∧ G ∈ K.faces)
    (hst : stable h R S')
    {C : Finset (Finset V)} {E : Finset V} (hE : E = ∅ ∨ E ∈ C)
    (hC : ∀ G ∈ C, G ⊆ E) {v : V} (hv : v ∉ E)
    (hW : ∀ G, R G → insert v E ⊆ G)
    (ha : ∀ a, S' a → ∀ s, simplex h s → δ L a s ≠ 0 →
      insert (insert v E) C ⊆ nodes h s ∧ marked R (nodes h s))
    (hp : focus h U S' (fun T => C ⊆ T ∧ marked R T)) :
    focus h U S' (fun T => insert (insert v E) C ⊆ T ∧ marked R T) := by
  let W := insert v E
  let P (D T : Finset (Finset V)) := C ⊆ T ∧ marked R T ∧ ∃ G ∈ D, G ∈ T
  have mono (D) : Monotone (P D) := by
    rintro T U htu ⟨h1,h2,G,h3,h4⟩
    exact ⟨h1.trans htu,marked_mono R htu h2,G,h3,htu h4⟩
  have loop (D : Finset (Finset V)) (hD : ∀ G ∈ D, W ⊆ G ∧ G ∈ T₀)
      (hd : ∀ G ∈ D, ∀ R, W ⊆ R → R ⊆ G → R ∈ D)
      (H : focus h U S' (P D)) :
      focus h U S' (fun T => insert W C ⊆ T ∧ marked R T) := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      by_cases hall : ∀ G ∈ D, G = W
      · apply H.weaken
        rintro s _ _ ⟨h1,h2,G,h3,h4⟩
        exact ⟨Finset.insert_subset (hall G h3 ▸ h4) h1,h2⟩
      push Not at hall
      obtain ⟨R,hR,hr⟩ := hall
      obtain ⟨G,hG,hmax⟩ := D.exists_max_image Finset.card ⟨R,hR⟩
      have hwg : W ⊂ G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨(hD _ hG).1,?_⟩
        intro he
        exact hr (Finset.eq_of_subset_of_card_le (hD _ hR).1
          (he ▸ hmax R hR)).symm
      have hvg : v ∈ G := (hD _ hG).1 (Finset.mem_insert_self _ _)
      let J := G.erase v
      have hej : E ⊂ J := by
        have hsub : E ⊆ J := fun x hx => Finset.mem_erase.mpr
          ⟨fun e => hv (e ▸ hx),(hD _ hG).1 (Finset.mem_insert_of_mem hx)⟩
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub,fun he => (Finset.ssubset_iff_subset_ne.mp hwg).2 ?_⟩
        change insert v E = G
        rw [he]
        exact Finset.insert_erase hvg
      have jn : J.Nonempty := Finset.card_pos.mp
        (lt_of_le_of_lt (Nat.zero_le _) (Finset.card_lt_card hej))
      have jg : J ⊆ G := Finset.erase_subset _ _
      have jf := hU _ _ jg ((hT _).mp (hD _ hG).2).1
      have hvj : v ∉ J := Finset.notMem_erase _ _
      apply ih (D.erase G) (Finset.erase_ssubset hG)
      · exact fun U hu => hD U (Finset.mem_of_mem_erase hu)
      · intro U hu V' hV hVU
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
        refine Finset.mem_erase.mpr ⟨?_,hd _ hm V' hV hVU⟩
        rintro rfl
        exact hne (Finset.eq_of_subset_of_card_le hVU (hmax U hm)).symm
      have hk := ((hT _).mp (hD _ hG).2).2
      have hw : W ∈ D.erase G := Finset.mem_erase.mpr
        ⟨(Finset.ssubset_iff_subset_ne.mp hwg).2,hd _ hG _ Finset.Subset.rfl (hD _ hG).1⟩
      apply reduce_cone hU hst H (mono _) (mono _) _ (fun _ ht => ht.2.1) (K.down hk jg)
        jf jn (fun hj => hvj (hW _ hj (Finset.mem_insert_self _ _)))
      · intro s hs _ ht hn
        have eqG (U) (hu : U ∈ D) (hU : U ∈ nodes h s) : U = G :=
          Classical.byContradiction fun ne => hn ⟨ht.1,ht.2.1,U,Finset.mem_erase.mpr ⟨ne,hu⟩,hU⟩
        obtain ⟨U,hu,hU⟩ := ht.2.2
        have hg : G ∈ nodes h s := eqG U hu hU ▸ hU
        refine ⟨⟨?_,?_,G,hG,Finset.mem_erase.mpr ⟨fun e => hvj (e ▸ hvg),hg⟩⟩,?_,?_⟩
        · intro R hR
          refine Finset.mem_erase.mpr ⟨?_,ht.1 hR⟩
          rintro rfl
          exact (Finset.card_lt_card hej).not_ge (Finset.card_le_card (hC _ hR))
        · obtain ⟨Z,hZ,hRZ⟩ := ht.2.1
          have hvZ := hW _ hRZ (Finset.mem_insert_self _ _)
          exact ⟨Z,Finset.mem_erase.mpr ⟨fun e => hvj (e ▸ hvZ),hZ⟩,hRZ⟩
        · rintro ⟨_,_,R,hR,hR'⟩
          obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hR
          rcases Finset.mem_insert.mp hR' with rfl|hR'
          · exact hvj ((hD _ hm).1 (Finset.mem_insert_self _ _))
          exact ne (eqG _ hm hR')
        intro R hR
        rcases nodes_linear hs hR hg with hRG|hGR
        · by_cases hvR : v ∈ R
          · have hER : E ⊆ R := by
              rcases hE with he|he
              · rw [he]; exact Finset.empty_subset _
              exact (nodes_linear hs (ht.1 he) hR).resolve_right (fun e => hv (e hvR))
            have he := eqG R (hd _ hG R (Finset.insert_subset hvR hER) hRG) hR
            exact .inr (he.symm ▸ jg)
          exact .inl fun x hx => Finset.mem_erase.mpr ⟨fun e => hvR (e ▸ hx),hRG hx⟩
        exact .inr (jg.trans hGR)
      · intro a hs s hss hn
        by_contra he
        obtain ⟨h1,h2⟩ := ha a hs s hss he
        exact hn ⟨(Finset.subset_insert W C).trans h1,h2,W,hw,h1 (Finset.mem_insert_self _ _)⟩
  let D := T₀.filter (fun G => W ⊆ G)
  apply loop D
  · intro G hg
    exact (Finset.mem_filter.mp hg).symm
  · intro G hg R' hR' hRG
    obtain ⟨hu,hk⟩ := (hT _).mp (Finset.mem_filter.mp hg).1
    exact Finset.mem_filter.mpr ⟨(hT _).mpr ⟨hU _ _ hRG hu,K.down hk hRG⟩,hR'⟩
  apply hp.weaken
  intro s hs hu ht
  obtain ⟨G,hg,hR⟩ := ht.2
  exact ⟨ht.1,ht.2,G,Finset.mem_filter.mpr ⟨(hT _).mpr
    ⟨hU _ _ (node_data hs hg).2.2 hu,(node_data hs hg).1⟩,hW _ hR⟩,hg⟩

def Reduced (h : Triangulation K X) (F : Finset V) (a : Co L (n+1))
    (P : Finset (Finset V) → Prop) :=
  ∃ b : Co L n, (∀ s, F ∉ nodes h s → b s = 0) ∧
    ∀ s, simplex h s → lastFace h s ⊆ F → ¬P (nodes h s) → (a-δ L b) s = 0

lemma advance {a : Co L (n+1)} (ha : ∀ s, simplex h s → δ L a s = 0)
    {C : Finset (Finset V)} {E : Finset V} (hE : E = ∅ ∨ E ∈ C)
    (hC : ∀ R ∈ C, R ⊆ E) {v : V} (hv : v ∉ E) (hW : insert v E ⊆ F)
    (hp : Reduced h F a (fun T => C ⊆ T ∧ F ∈ T)) :
    Reduced h F a (fun T => insert (insert v E) C ⊆ T ∧ F ∈ T) := by
  let U (G : Finset V) := G ⊆ F
  let R (G : Finset V) := G = F
  let S' (c : Co L (n+1)) := ∃ b : Co L n, (∀ t, F ∉ nodes h t → b t = 0) ∧ c = a - δ L b
  have hm (T) : marked R T ↔ F ∈ T := by simp [marked,R]
  have hst : stable h R S' := by
    rintro _ ⟨b,hb,rfl⟩ c hc
    refine ⟨b+c,fun t ht => by rw [Pi.add_apply,hb t ht,hc t (by rwa [hm]),add_zero],?_⟩
    have D : δ L (b+c) = δ L b + δ L c := by
      funext t
      simp only [δ,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    rw [D,sub_sub]
  have H : focus h U S' (fun T => insert (insert v E) C ⊆ T ∧ marked R T) := by
    apply advance_focus (fun _ _ h e => h.trans e) (F.powerset.filter fun G => G ∈ K.faces)
      (fun G => by simp) hst hE hC hv (fun G h => (show G = F from h).symm ▸ hW)
    · rintro _ ⟨b,_,rfl⟩ s hs hn
      rw [delta_sub,δ_squared,sub_zero,ha _ hs] at hn
      exact (hn rfl).elim
    obtain ⟨b,hb,hc⟩ := hp
    exact ⟨_,⟨b,hb,rfl⟩,by simpa only [hm] using hc⟩
  obtain ⟨_,⟨b,hb,rfl⟩,hc⟩ := H
  exact ⟨b,hb,by simpa only [hm] using hc⟩

lemma concentrate {a : Co L (n+1)} (ha : ∀ s, simplex h s → δ L a s = 0)
    (h0 : ∀ s, simplex h s → (lastFace h s).card < F.card → a s = 0) :
    ∃ C : Finset (Finset V), C.card = F.card ∧
      Reduced h F a (fun T => C ⊆ T ∧ F ∈ T) := by
  have aux (E : Finset V) (he : E ⊆ F) :
      ∃ C : Finset (Finset V), C.card = E.card ∧ (E = ∅ ∨ E ∈ C) ∧
        (∀ R ∈ C, R ⊆ E) ∧ Reduced h F a (fun T => C ⊆ T ∧ F ∈ T) := by
    induction E using Finset.induction_on with
    | empty =>
      refine ⟨∅,rfl,.inl rfl,by simp,0,fun _ _ => rfl,?_⟩
      intro s hs hsf hn
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsf,fun e => hn ⟨Finset.empty_subset _,e ▸ last_node h s⟩⟩)
      rw [Pi.sub_apply,h0 _ hs hlt]
      simp [δ]
    | @insert v E hv ih =>
      obtain ⟨C,hc,hE,hC,hp⟩ := ih ((Finset.subset_insert v E).trans he)
      have hn : insert v E ∉ C := fun h => hv (hC _ h (Finset.mem_insert_self _ _))
      refine ⟨insert (insert v E) C,?_,.inr (Finset.mem_insert_self _ _),?_,
        advance ha hE hC hv he hp⟩
      · rw [Finset.card_insert_of_notMem hv,Finset.card_insert_of_notMem hn,hc]
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl|hR
      · exact Finset.Subset.rfl
      exact (hC _ hR).trans (Finset.subset_insert _ _)
  obtain ⟨C,hc,_,_,hp⟩ := aux F Finset.Subset.rfl
  exact ⟨C,hc,hp⟩
end Match

section Saturated

lemma extend_nodes {E H : Finset V} (hEH : E ⊆ H) {T : Finset (Finset V)}
    (hc : T.card = E.card) (ht : ∀ G ∈ T, G.Nonempty ∧ G ⊆ E)
    (hl : ∀ G ∈ T, ∀ R ∈ T, G ⊆ R ∨ R ⊆ G) :
    ∃ U : Finset (Finset V), T ⊆ U ∧ U.card = H.card ∧
      (∀ G ∈ U, G.Nonempty ∧ G ⊆ H) ∧ (∀ G ∈ U, ∀ R ∈ U, G ⊆ R ∨ R ⊆ G) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases he : E = H
    · subst H
      exact ⟨T,Finset.Subset.rfl,hc,ht,hl⟩
    obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp (show ¬H ⊆ E from fun h => he (Finset.Subset.antisymm hEH h))
    have hu := Finset.erase_subset v H
    obtain ⟨U,hU,huC,hG,hL⟩ := ih (H.erase v) (Finset.erase_ssubset hv)
      (fun x hx => Finset.mem_erase.mpr ⟨fun e => hv' (e ▸ hx),hEH hx⟩)
    have hn : H ∉ U := fun h => Finset.notMem_erase _ _ ((hG H h).2 hv)
    refine ⟨insert H U,hU.trans (Finset.subset_insert _ _),?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hn,huC,Finset.card_erase_add_one hv]
    · intro G hg
      rcases Finset.mem_insert.mp hg with he|hm
      · subst G; exact ⟨⟨v,hv⟩,Finset.Subset.rfl⟩
      exact ⟨(hG G hm).1,(hG G hm).2.trans hu⟩
    intro G hg R hr
    rcases Finset.mem_insert.mp hg with eg|mg <;>
      rcases Finset.mem_insert.mp hr with er|mr
    · subst G R; exact .inl Finset.Subset.rfl
    · subst G; exact .inr ((hG _ mr).2.trans hu)
    · subst R; exact .inl ((hG _ mg).2.trans hu)
    exact hL _ mg _ mr

lemma flag_of_rank {s : S X n} (hs : simplex h s)
    (hc : (lastFace h s).card ≤ n+1) : flag h s := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [lastFace_eq h hf (fun t => funext (he t))] at hc
  have hm : Monotone (fun j => (f j).card - j.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have H := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := j)))
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  refine ⟨f,hf,fun i => ⟨(hK i).1,?_⟩,he⟩
  have hlo := hm (Fin.zero_le i)
  have hhi := hm (Fin.le_last i)
  have hn := Finset.card_pos.mpr (hK 0).2
  simp only [Fin.val_zero,Fin.val_last] at *
  omega

lemma coords_zero {s : S X n} (hs : simplex h s) {v : V} (hv : v ∉ lastFace h s)
    (u : D n) : (h.symm (eval s u)).val v = 0 := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [lastFace_eq h hf (fun t => funext (he t))] at hv
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by
    rw [ite_eq_right (show v ∉ f i from fun e => hv (hf.monotone (Fin.le_last _) e)),mul_zero]

lemma last_coords {s : S X n} (hs : simplex h s) :
    (h.symm (eval s (.single (Fin.last n)))).val = bary (lastFace h s) := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [lastFace_eq h hf (fun t => funext (he t))]
  funext v
  rw [he]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · simp [bary]
  intro i _ hi
  simp [Ne.symm hi]

lemma inside_of_last {s : S X n} {t : S X p} {A : Set X} (ha : faceClosed h A)
    (hs : simplex h s) (ht : simplex h t) (he : lastFace h t ⊆ lastFace h s)
    (hi : inside A s) : inside A t := by
  intro u
  apply ha _ (hi (.single (Fin.last n)))
  intro v hv
  rw [last_coords hs] at hv
  exact coords_zero ht (fun h => (bary_pos (he h)).ne' hv) u

lemma coface (M : PLManifold) (h : Triangulation K M)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hr : relZero (bd M) (w-z)) {F : Finset V} (hF : F ∈ K.faces) (hn : F.Nonempty) :
    ∃ H ∈ K.faces, F ⊆ H ∧ H.card = M.dim+1 := by
  let x : ↥(realization K) := ⟨bary F,mem_iUnion₂.mpr ⟨F,hF,bary_mem hn⟩⟩
  obtain ⟨s,hs,_,u,hu⟩ := covers M hz hr (h x)
  have hf := (hw.1 s).mp hs
  refine ⟨lastFace h s,lastFace_mem (of_flag hf),?_,?_⟩
  · intro v hv
    by_contra hne
    have H := coords_zero (of_flag hf) hne u
    rw [hu,h.symm_apply_apply] at H
    exact (bary_pos hv).ne' H
  obtain ⟨f,hf,hK,he⟩ := hf
  rw [lastFace_eq h hf (fun t => funext (he t))]
  exact (hK _).2

lemma extend_front (M : PLManifold) (h : Triangulation K M)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hr : relZero (bd M) (w-z)) (e : p+q=M.dim)
    {t : S M p} (ht : simplex h t) (hc : (lastFace h t).card = p+1) :
    ∃ s ∈ w.support, front e s = t ∧ ¬inside (bd M) (back e s) := by
  obtain ⟨H,hH,hsu,hcard⟩ := coface M h hz hw hr (lastFace_mem ht)
    (node_data ht (last_node h t)).2.1
  obtain ⟨U,hU,huc,hG,hL⟩ := extend_nodes hsu ((nodes_card ht).trans hc.symm)
    (fun G hg => (node_data ht hg).2) (fun _ hg _ hr => nodes_linear ht hg hr)
  obtain ⟨s,hs,he⟩ := realize_nodes h U (huc.trans hcard)
    (fun G hg => ⟨K.down hH (hG _ hg).2,(hG G hg).1⟩) hL
  have hf := flag_of_rank hs (lastFace_bounds M h hs).2
  have ht' := ((FlagComparison.closure h).2 e s hf)
  refine ⟨s,(hw.1 s).mpr hf,?_,?_⟩
  · symm
    apply nodes_inj ht ht'.1
    apply Finset.eq_of_subset_of_card_le _ (by rw [nodes_card ht,nodes_card ht'.1])
    intro G hg
    have hgc := (Finset.card_le_card (node_data ht hg).2.2).trans hc.le
    obtain ⟨f,hf,hK,hf'⟩ := hf
    have hm : StrictMono (fun j : Fin (p+1) => f ⟨0+j.val,by omega⟩) :=
      fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
    rw [nodes_eq h hm (interval_blend (h := h) (s := s) (f := f)
      (fun u => funext (hf' u)) 0 p (by omega))]
    rw [← he,nodes_eq h hf (fun u => funext (hf' u))] at hU
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hU hg)
    rw [(hK i).2] at hgc
    exact Finset.mem_image.mpr ⟨⟨i.val,by omega⟩,Finset.mem_univ _,by simp⟩
  · have htop : (lastFace h (back e s)).card = M.dim+1 := by
      obtain ⟨f,hf,hK,hf'⟩ := hf
      have hm : StrictMono (fun j : Fin (q+1) => f ⟨p+j.val,by omega⟩) :=
        fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
      rw [lastFace_eq h hm (interval_blend (h := h) (s := s) (f := f)
        (fun u => funext (hf' u)) p q e.le)]
      simp only [(hK _).2,Fin.val_last,e]
    let x := eval (back e s) (.single (Fin.last q))
    have hx : (h.symm x).val = bary (lastFace h (back e s)) := last_coords ht'.2
    intro hi
    exact (top_face_open M h (lastFace_mem ht'.2) htop x
      (by rw [hx]; exact bary_mem (node_data ht'.2 (last_node _ _)).2.1)
      (fun i hi => by rw [hx]; exact bary_pos hi)).2 (hi _)

end Saturated

section FrontCalculation

lemma detect_front (e : p+q=n) {w : ZChain X n} (hw : oriented h w)
    {s : S X n} (hs : s ∈ w.support) (a : Co L p)
    (ha : ∀ t, simplex h t → lastFace h t = lastFace h (front e s) →
      t ≠ front e s → a t = 0) (hz : cap L e a w (back e s) = 0) :
    a (front e s) = 0 := by
  let c : Co L p := Pi.single (front e s) (a (front e s))
  have h1 : c (front e s) = a (front e s) := Pi.single_eq_same _ _
  have h2 : ∀ t, t ≠ front e s → c t = 0 := fun _ hn => Pi.single_eq_of_ne hn _
  have E : cap L e c w (back e s) = cap L e a w (back e s) := by
    apply cap_at_face L e hw
    intro t ht he
    by_cases hn : t = front e s
    · subst t; exact h1
    rw [h2 t hn,ha _ ht (he.trans (middle_face e ((hw.1 _).mp hs)).symm) hn]
  rw [← E,local_degree L e hw hs c h2,h1] at hz
  apply (AddEquiv.map_eq_zero_iff (between L s (affine (intervalInclusion 0 p n (by omega)))
    (affine (intervalInclusion p q n e.le)))).mp
  rcases hw.2 _ hs with H|H <;> simpa only [H,one_smul,neg_one_smul,neg_eq_zero] using hz

theorem front_calculation (M : PLManifold) (h : Triangulation K M)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hw : oriented h w)
    (hc : relCycle (bd M) w) (hr : relZero (bd M) (w-z))
    (E : System.{0,v} M) {A B : Set M}
    (hAB : A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) : frontStep E h A B w := by
  have hA : faceClosed h A := by
    rcases hAB with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact boundary_subcomplex M h
    exact fun _ hx => hx.elim
  have hB : B ⊆ bd M := by
    rcases hAB with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact empty_subset _
    exact Subset.rfl
  have hT : bd M ⊆ A ∨ bd M ⊆ B := by
    rcases hAB with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact .inl Subset.rfl
    exact .inr Subset.rfl
  intro p q e r hrank _ a ha hcap hlo
  apply patch_fronts E r a
  intro F _ hcard
  by_cases hbdy : ∃ u : S M p, simplex h u ∧ F ⊆ lastFace h u ∧ inside A u
  · obtain ⟨u,hu,hF,hi⟩ := hbdy
    refine ⟨0,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro t ht he
    rw [ha.1 _ ht (inside_of_last hA hu ht (he.symm ▸ hF) hi)]
    simp [δ]
  obtain ⟨C,hC,b,hb,H⟩ := concentrate (F := F) ha.2
    (fun t ht hlt => hlo t ht (hlt.trans_eq hcard))
  have hba : ∀ t, simplex h t → inside A t → b t = 0 := fun t ht hi =>
    hb t (fun hf => hbdy ⟨t,ht,(node_data ht hf).2.2,hi⟩)
  obtain ⟨b',hb',h1,h2⟩ := extend_relative h b hba
  refine ⟨b',hb',?_,?_⟩
  · intro t ht hlt
    rw [h1 t ht]
    exact hb t (fun hf => (Finset.ssubset_iff_subset_ne.mp hlt).2
      (Finset.Subset.antisymm hlt.1 (node_data ht hf).2.2))
  intro t ht he
  rw [h2 t ht,eq_comm,← sub_eq_zero]
  change (a - δ E b) t = 0 
  have hzero : cap E (q := q+1) (by omega) b w = 0 := by
    apply cap_vanishes E h _ hw b
    intro u hu huc
    apply hb
    intro hF
    have := Finset.card_le_card (node_data hu hF).2.2
    omega
  have hδ : onSet E B (cap E e (δ E b) w) := by
    have hi := flag_incidence E hT (q := q) (by omega) b hba hw hc
    rw [hzero,map_zero,zero_sub] at hi
    apply unsign E (p+1)
    intro s hs
    exact neg_eq_zero.mp (hi s hs)
  have hc' : onSet E B (cap E e (a-δ E b) w) := by
    rw [show cap E e (a-δ E b) w = cap E e a w - cap E e (δ E b) w by
      rw [eq_sub_iff_add_eq,← cap_add,sub_add_cancel]]
    exact onSet_sub hcap hδ
  by_cases hCt : C ⊆ nodes h t
  · have eqC : C = nodes h t := Finset.eq_of_subset_of_card_le hCt (by rw [nodes_card ht]; omega)
    have hct : (lastFace h t).card = p+1+1 := by rw [he,← hC,eqC,nodes_card ht]
    obtain ⟨s,hs,rfl,hi⟩ := extend_front M h hz hw hr e ht hct
    apply detect_front E e hw hs (a-δ E b)
    · intro u hu heu hn
      apply H u hu (heu.trans he).subset
      rintro ⟨hcu,_⟩
      have eu : C = nodes h u := Finset.eq_of_subset_of_card_le hcu (by
        rw [nodes_card hu,eqC,nodes_card ht])
      exact hn (nodes_inj hu ht (eu.symm.trans eqC))
    exact hc' _ (fun H => hi fun u => hB (H u))
  exact H t ht he.subset (fun h => hCt h.1)

end FrontCalculation

section Prefix
variable {L} {B : Set X} {F : Finset V} {R : Finset V → Prop}

lemma focus_flag (hf : K.faces.Finite) {u : S X p} (hu : flag h u)
    (hR : ∀ G, R G → lastFace h u ⊆ G)
    (b : Co L n) (hb : ∀ t, simplex h t → b t ≠ 0 → marked R (nodes h t))
    (ha : ∀ s, simplex h s → δ L b s ≠ 0 →
      nodes h u ⊆ nodes h s ∧ marked R (nodes h s)) :
    ∃ c : Co L n, δ L c = δ L b ∧ ∀ t, simplex h t → c t ≠ 0 →
      nodes h u ⊆ nodes h t ∧ marked R (nodes h t) := by
  let S' (c : Co L n) := δ L c = δ L b
  have hst : stable h R S' := by
    unfold S'
    cases n with
    | zero => trivial
    | succ k =>
      intro a he d _
      rw [delta_sub,δ_squared,sub_zero,he]
  let done (C : Finset (Finset V)) :=
    focus h (fun _ => True) S' (fun T => C ⊆ T ∧ marked R T)
  obtain ⟨f,hm,hk,he⟩ := hu
  have hn := nodes_eq h hm (fun t => funext (he t))
  have hl := lastFace_eq h hm (fun t => funext (he t))
  have next {C : Finset (Finset V)} {E : Finset V} (hE : E = ∅ ∨ E ∈ C)
      (hC : ∀ G ∈ C, G ⊆ E) (hsub : C ⊆ nodes h u) (hd : done C)
      (i : Fin (p+1)) (hei : E ⊆ f i) (hc : E.card = i.val) :
      done (insert (f i) C) := by
    obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp (show ¬ f i ⊆ E from by
      intro H
      have := Finset.card_le_card H
      rw [(hk i).2,hc] at this
      omega)
    have hw : insert v E = f i := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hv hei) (by rw [Finset.card_insert_of_notMem hv',hc,(hk i).2])
    rw [← hw]
    apply advance_focus (fun _ _ _ _ => trivial) hf.toFinset (fun G => by simp) hst hE hC hv'
      _ _ hd
    · intro G hg
      rw [hw]
      exact (hm.monotone (Fin.le_last i)).trans (hl ▸ hR G hg)
    · intro a hs s hss hne
      rw [show δ L a = δ L b from hs] at hne
      obtain ⟨h1,h2⟩ := ha s hss hne
      rw [hw]
      exact ⟨Finset.insert_subset (h1 (by rw [hn]; exact Finset.mem_image_of_mem f (Finset.mem_univ i))) (hsub.trans h1),h2⟩
  have hall (i : Fin (p+1)) : ∃ C, done C ∧ C ⊆ nodes h u ∧
      (∀ G ∈ C, G ⊆ f i) ∧ ∀ j ≤ i, f j ∈ C := by
    induction i using Fin.induction with
    | zero =>
      have hd : done ∅ := by
        refine ⟨b,rfl,fun s hs _ hn => Classical.byContradiction fun he =>
          hn ⟨Finset.empty_subset _,hb _ hs he⟩⟩
      refine ⟨insert (f 0) ∅,next (E := ∅) (.inl rfl) (by simp) (Finset.empty_subset _)
        hd 0 (Finset.empty_subset _) rfl,?_,?_,?_⟩
      · rw [hn]; simp
      · simp
      intro j hj
      rw [show j = 0 from le_antisymm hj (Fin.zero_le _)]; simp
    | succ i ih =>
      obtain ⟨C,hd,hsub,hC,hj⟩ := ih
      have hl' := hm.monotone (Fin.castSucc_lt_succ (i := i)).le
      refine ⟨insert (f i.succ) C,next (.inr (hj _ le_rfl)) hC hsub hd i.succ hl'
        (hk i.castSucc).2,?_,?_,?_⟩
      · exact Finset.insert_subset (by rw [hn]; simp) hsub
      · intro G hg
        rcases Finset.mem_insert.mp hg with e|hm'
        · exact e.subset
        exact (hC _ hm').trans hl'
      intro j hj'
      by_cases hj'' : j = i.succ
      · rw [hj'']; exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (hj j (by have H := Fin.lt_def.mp (lt_of_le_of_ne hj' hj''); rw [Fin.val_succ] at H; exact Nat.le_of_lt_succ H))
  obtain ⟨C,⟨c,hc,H⟩,_,_,hj⟩ := hall (Fin.last p)
  refine ⟨c,hc,?_⟩
  intro t ht hne
  have hCT : C ⊆ nodes h t ∧ marked R (nodes h t) :=
    Classical.byContradiction fun h => hne (H t ht trivial h)
  rw [hn]
  exact ⟨Finset.image_subset_iff.mpr fun i _ => hCT.1 (hj i (Fin.le_last _)),hCT.2⟩

def visible (h : Triangulation K X) (F : Finset V) (B : Set X) (G : Finset V) :=
  F ⊆ G ∧ ∀ x : X, (h.symm x).val = bary G → x ∉ B

lemma visible_iff (hB : faceClosed h B) {s : S X n} (hs : simplex h s) :
    marked (visible h F B) (nodes h s) ↔ F ⊆ lastFace h s ∧ ¬inside B s := by
  constructor
  · rintro ⟨G,hG,hF,hx⟩
    refine ⟨hF.trans (node_data hs hG).2.2,?_⟩
    intro hi
    let x : ↥(realization K) := ⟨bary G,mem_iUnion₂.mpr
      ⟨G,(node_data hs hG).1,bary_mem (node_data hs hG).2.1⟩⟩
    apply hx (h x) (by rw [h.symm_apply_apply])
    apply hB _ (hi (.single (Fin.last n)))
    intro v hv
    rw [last_coords hs] at hv
    rw [h.symm_apply_apply]
    exact (bary_mem (node_data hs hG).2.1).2.1 v
      (fun hm => (bary_pos ((node_data hs hG).2.2 hm)).ne' hv)
  · rintro ⟨hf,hn⟩
    refine ⟨_,last_node h s,hf,?_⟩
    intro x he hx
    apply hn
    intro t
    apply hB _ hx
    intro v hv
    rw [he] at hv
    exact coords_zero hs (fun hv' => (bary_pos hv').ne' hv) t

end Prefix

section Join

lemma first_node {s : S X n} (hs : simplex h s) : common h s ∈ nodes h s ∧
    ∀ G ∈ nodes h s, common h s ⊆ G := by
  obtain ⟨f,hf,_,he⟩ := hs
  rw [common_eq_first hf (fun t => funext (he t)),nodes_eq h hf (fun t => funext (he t))]
  refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0),?_⟩
  intro G hG
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hG
  exact hf.monotone (Fin.zero_le i)

lemma prefix_nodes (e : p+q=n) {s : S X n} (hs : simplex h s) :
    nodes h (front e s) ⊆ nodes h s ∧ nodes h (back e s) ⊆ nodes h s ∧
    lastFace h (front e s) = common h (back e s) ∧ lastFace h (back e s) = lastFace h s := by
  obtain ⟨f,hf,_,he⟩ := hs
  have h1 : StrictMono (fun j : Fin (p+1) => f ⟨0+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  have h2 : StrictMono (fun j : Fin (q+1) => f ⟨p+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  have h0 : ∀ u, (h.symm (eval s u)).val = blend f u := fun u => funext (he u)
  have hf' := interval_blend h0 0 p (by omega)
  have hb' := interval_blend h0 p q e.le
  unfold front back
  rw [nodes_eq h h1 hf',nodes_eq h h2 hb',nodes_eq h hf h0,
    lastFace_eq h h1 hf',common_eq_first h2 hb',lastFace_eq h h2 hb',lastFace_eq h hf h0]
  exact ⟨Finset.image_subset_iff.mpr (fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    Finset.image_subset_iff.mpr (fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    by simp,by simp [e]; rfl⟩

lemma flag_card {s : S X n} (hs : flag h s) : (lastFace h s).card = n+1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [lastFace_eq h hf (fun u => funext (he u))]
  exact (hK _).2

lemma prefix_eq (e : p+q=n) {u : S X p} {s : S X n} (hu : flag h u)
    (hs : simplex h s) (hsub : nodes h u ⊆ nodes h s) : front e s = u := by
  have ht : simplex h (front e s) := simplex_interval hs _ _ _
  symm
  apply nodes_inj (of_flag hu) ht
  apply Finset.eq_of_subset_of_card_le _ (by rw [nodes_card ht,nodes_card (of_flag hu)])
  intro G hg
  have hgc := (Finset.card_le_card (node_data (of_flag hu) hg).2.2).trans (flag_card hu).le
  obtain ⟨f,hf,hK,he⟩ := hs
  have hm : StrictMono (fun j : Fin (p+1) => f ⟨0+j.val,by omega⟩) :=
    fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
  rw [nodes_eq h hm (interval_blend (h := h) (s := s) (f := f)
    (fun u => funext (he u)) 0 p (by omega))]
  rw [nodes_eq h hf (fun u => funext (he u))] at hsub
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hsub hg)
  have H : ∀ j, j.val+1 ≤ (f j).card := by
    intro j
    induction j using Fin.induction with
    | zero => exact Finset.card_pos.mpr (hK 0).2
    | succ i ih =>
      have hh := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i)))
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  have := H i
  exact Finset.mem_image.mpr ⟨⟨i.val,by omega⟩,Finset.mem_univ _,by simp⟩

lemma joined_flags (e : p+q=n) {u : S X p} {t : S X q} (hu : flag h u)
    (ht : simplex h t) (hm : common h t = lastFace h u) :
    ∃ s : S X n, simplex h s ∧ front e s = u ∧ back e s = t := by
  have hs := of_flag hu
  have H (G) (hg : G ∈ nodes h u) (R) (hr : R ∈ nodes h t) : G ⊆ R :=
    ((node_data hs hg).2.2.trans hm.symm.subset).trans ((first_node ht).2 R hr)
  have hi : nodes h u ∩ nodes h t = {lastFace h u} := by
    ext G
    rw [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hg,hr⟩
      exact Finset.Subset.antisymm (node_data hs hg).2.2
        (hm.symm.subset.trans ((first_node ht).2 _ hr))
    rintro rfl
    exact ⟨last_node _ _,hm ▸ (first_node ht).1⟩
  have hc : (nodes h u ∪ nodes h t).card = n+1 := by
    have := Finset.card_union_add_card_inter (nodes h u) (nodes h t)
    rw [hi,Finset.card_singleton,nodes_card hs,nodes_card ht] at this
    omega
  obtain ⟨s,hss,he⟩ := realize_nodes h _ hc (by
    intro G hg
    rcases Finset.mem_union.mp hg with hg|hg
    · exact ⟨(node_data hs hg).1,(node_data hs hg).2.1⟩
    · exact ⟨(node_data ht hg).1,(node_data ht hg).2.1⟩) (by
    intro G hg R hr
    rcases Finset.mem_union.mp hg with hg|hg <;> rcases Finset.mem_union.mp hr with hr|hr
    · exact nodes_linear hs hg hr
    · exact .inl (H _ hg _ hr)
    · exact .inr (H _ hr _ hg)
    exact nodes_linear ht hg hr)
  have hf := prefix_eq e hu hss (by rw [he]; exact Finset.subset_union_left)
  refine ⟨s,hss,hf,?_⟩
  have hb : simplex h (back e s) := simplex_interval hss _ _ _
  apply nodes_inj hb ht
  apply Finset.eq_of_subset_of_card_le _ (by rw [nodes_card hb,nodes_card ht])
  intro G hg
  obtain ⟨_,hsub,hm',_⟩ := prefix_nodes e hss
  rw [he] at hsub
  rw [hf] at hm'
  rcases Finset.mem_union.mp (hsub hg) with hG|hG
  · have H := Finset.Subset.antisymm (node_data hs hG).2.2
      (hm'.subset.trans ((first_node hb).2 _ hg))
    rw [H,← hm]
    exact (first_node ht).1
  exact hG

end Join
lemma split_simplex (e : p+q=n) {s t : S X n} (hs : simplex h s) (ht : simplex h t)
    (h1 : front e s = front e t) (h2 : back e s = back e t) : s = t := by
  obtain ⟨f,hf,_,he⟩ := hs
  obtain ⟨g,hg,_,he'⟩ := ht
  have H (a k : ℕ) (ha : a+k ≤ n) (ha' : interval s a k ha = interval t a k ha) :
      (fun j : Fin (k+1) => f ⟨a+j.val,by omega⟩) =
      (fun j : Fin (k+1) => g ⟨a+j.val,by omega⟩) := by
    apply blend_unique (h := h) (s := interval s a k ha)
    · exact fun _ _ hij => hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
    · exact fun _ _ hij => hg (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij _))
    · exact interval_blend (s := s) (h := h) (f := f) (fun t => funext (he t)) _ _ _
    · rw [ha']
      exact interval_blend (s := t) (h := h) (f := g) (fun t => funext (he' t)) _ _ _
  have hfg : f = g := by
    funext i
    by_cases hi : i.val ≤ p
    · simpa using congrFun (H 0 p (by omega) h1) ⟨i.val,by omega⟩
    · simpa [Nat.add_sub_of_le (Nat.le_of_lt (lt_of_not_ge hi))] using
        congrFun (H p q e.le h2) ⟨i.val-p,by omega⟩
  subst g
  apply (simplexEquiv (TopCat.of X) n).injective
  ext u
  apply h.symm.injective
  exact Subtype.ext (funext fun v => (he u v).trans (he' u v).symm)

section Lift
variable {L} {Y : Type v} [AddCommGroup Y]

def trivialSystem (X : Type) [TopologicalSpace X] (Y : Type v) [AddCommGroup Y] :
    System.{0,v} X where
  F _ := Y
  ab _ := inferInstance
  transport _ := AddEquiv.refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

def spike (L : System.{0,v} X) (u : S X p) (x : L.F (pt u)) : Co L p := Pi.single u x

lemma spike_off (u : S X p) (x : L.F (pt u)) {t : S X p} (h : t ≠ u) :
    spike L u x t = 0 := Pi.single_eq_of_ne h _

lemma spike_self (u : S X p) (x : L.F (pt u)) : spike L u x u = x :=
  Pi.single_eq_same _ _

def along (L : System.{0,v} X) (e : p+q=n) (s : S X n) :
    L.F (pt (front e s)) ≃+ L.F (pt (back e s)) :=
  between L s (affine (intervalInclusion 0 p n (by omega)))
    (affine (intervalInclusion p q n e.le))

lemma term_eq (e : p+q=n) (s : S X n) (a : Co L p) :
    term L e a s = incl L (back e s) (along L e s (a (front e s))) := rfl

def raiseCo (L : System.{0,v} X) (e : p+q=n) (u : S X p) (a : Co (dualSystem L Y) q) :
    Co (trivialSystem X (L.F (pt u) →ₗ[ℤ] Y)) n := fun s =>
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => pairing L a (term L e (spike L u x) s)
    map_zero' := by simp [term_eq,spike]
    map_add' := by
      intro x y
      have H : spike L u (x+y) = spike L u x + spike L u y := by
        funext t
        by_cases ht : t = u
        · subst t; rw [Pi.add_apply,spike_self,spike_self,spike_self]
        rw [Pi.add_apply,spike_off _ _ ht,spike_off _ _ ht,spike_off _ _ ht,add_zero]
      rw [H,term_eq,term_eq,term_eq,Pi.add_apply,map_add,map_add,map_add] }

lemma raise_eval (e : p+q=n) (u : S X p) (a : Co (dualSystem L Y) q) (s : S X n)
    (x : L.F (pt u)) :
    (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u a s) x =
      (show L.F (pt (back e s)) →ₗ[ℤ] Y from a (back e s))
        (along L e s (spike L u x (front e s))) := by
  change pairing L a (term L e (spike L u x) s) = _
  rw [term_eq,pairing_incl]

lemma raise_off (e : p+q=n) (u : S X p) (a : Co (dualSystem L Y) q)
    {s : S X n} (hne : front e s ≠ u) : raiseCo L e u a s = 0 := by
  change (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u a s) = 0
  ext x
  rw [raise_eval,spike_off _ _ hne,map_zero,map_zero,LinearMap.zero_apply]

lemma raise_support (e : p+q=n) (h : Triangulation K X) (u : S X p) {B : Set X}
    (a : Co (dualSystem L Y) q) (ha : ∀ t, simplex h t → inside B t → a t = 0)
    (s : S X n) (hs : simplex h s) (hn : raiseCo L e u a s ≠ 0) :
    nodes h u ⊆ nodes h s ∧ lastFace h u ⊆ lastFace h s ∧ ¬inside B s := by
  have hf : front e s = u := Classical.byContradiction fun he => hn (raise_off e u a he)
  obtain ⟨h1,_,hm,hl⟩ := prefix_nodes e hs
  rw [hf] at h1 hm
  have hb : simplex h (back e s) := simplex_interval hs _ _ _
  refine ⟨h1,hm.subset.trans ((node_data hb (first_node hb).1).2.2.trans hl.subset),?_⟩
  intro hi
  have h0 := ha (back e s) hb (fun t => hi (affine (intervalInclusion p q n e.le) t))
  apply hn
  change (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u a s) = 0
  ext x
  rw [raise_eval,h0]
  rfl

lemma raise_inj (e : p+q=n) {u : S X p} (hu : flag h u)
    {a b : Co (dualSystem L Y) q}
    (he : ∀ s, simplex h s → raiseCo L e u a s = raiseCo L e u b s)
    (t : S X q) (ht : simplex h t) (hm : common h t = lastFace h u) : a t = b t := by
  obtain ⟨s,hs,rfl,rfl⟩ := joined_flags e hu ht hm
  change (show L.F (pt (back e s)) →ₗ[ℤ] Y from a _) = (show L.F (pt (back e s)) →ₗ[ℤ] Y from b _)
  ext x
  obtain ⟨z,rfl⟩ := (along L e s).surjective x
  have H := congrArg (fun f : L.F (pt (front e s)) →ₗ[ℤ] Y => f z) (he s hs)
  rw [raise_eval,raise_eval,spike_self] at H
  exact H

def upper (h : Triangulation K X) (F : Finset V) (B : Set X) (a : Co L n) :=
  ∀ t, simplex h t → a t ≠ 0 → common h t = F ∧ ¬inside B t

lemma wrong_rank {u : S X p} (hu : flag h u) {s : S X (p+1)}
    (hs : simplex h s) (he : lastFace h s = lastFace h u) : False := by
  obtain ⟨f,hf,hK,h⟩ := hs
  rw [lastFace_eq _ hf (fun t => funext (h t))] at he
  have H : ∀ i, i.val+1 ≤ (f i).card := by
    intro i
    induction i using Fin.induction with
    | zero => exact Finset.card_pos.mpr (hK 0).2
    | succ i ih =>
      have hh := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := i)))
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  have hh := H (Fin.last _)
  rw [he,flag_card hu,Fin.val_last] at hh
  omega

lemma upper_pair_zero {u : S X p} (hu : flag h u) {B : Set X}
    {a : Co (dualSystem L Y) q} (ha : upper h (lastFace h u) B a)
    (e : p+1+q=n) (b : Co L (p+1)) (s : S X n) (hs : simplex h s) :
    pairing L a (term L e b s) = 0 := by
  have hz : a (back e s) = 0 := by
    by_contra hn
    have H := (ha _ (simplex_interval hs _ _ _) hn).1
    exact wrong_rank hu (show simplex h (front e s) from simplex_interval hs _ _ _)
      ((prefix_nodes e hs).2.2.1.trans H)
  rw [term_eq,pairing_incl,hz]
  rfl

lemma raise_delta {u : S X p} (hu : flag h u) {B : Set X}
    {a : Co (dualSystem L Y) q} (ha : upper h (lastFace h u) B a)
    (s : S X (p+q+1)) (hs : simplex h s) :
    δ (trivialSystem X (L.F (pt u) →ₗ[ℤ] Y)) (raiseCo L rfl u a) s =
      (-1 : ℤ)^p • raiseCo L (q := q+1) (by omega) u (δ (dualSystem L Y) a) s := by
  let Z := L.F (pt u) →ₗ[ℤ] Y
  let f (i : Fin (p+q+2)) : Z := raiseCo L rfl u a (face i s)
  let g : Z := raiseCo L (q := q+1) (by omega) u (δ (dualSystem L Y) a) s
  change (∑ i : Fin (p+q+2), (-1 : ℤ)^i.val • f i) = (-1 : ℤ)^p • g
  ext x
  have H := congrArg (pairing L a) (term_boundary L (spike L u x) (q := q) s)
  rw [map_add,upper_pair_zero hu ha _ _ _ hs,zero_add,map_zsmul,pairing_d,map_sum] at H
  simp only [map_zsmul] at H
  rw [LinearMap.sum_apply]
  exact H.symm

lemma lower_cochain (e : p+q=n) {u : S X p} (hu : flag h u) {B : Set X}
    (c : Co (trivialSystem X (L.F (pt u) →ₗ[ℤ] Y)) n)
    (hc : ∀ s, simplex h s → c s ≠ 0 → nodes h u ⊆ nodes h s ∧ ¬inside B s)
    (hB : faceClosed h B) :
    ∃ a : Co (dualSystem L Y) q, upper h (lastFace h u) B a ∧
      ∀ s, simplex h s → raiseCo L e u a s = c s := by
  have aux (t : S X q) : ∃ a : Co (dualSystem L Y) q,
      (a t ≠ 0 → common h t = lastFace h u ∧ ¬inside B t) ∧
      ∀ s, simplex h s → front e s = u → back e s = t → raiseCo L e u a s = c s := by
    by_cases ht : ∃ s, simplex h s ∧ front e s = u ∧ back e s = t
    · obtain ⟨s,hs,rfl,rfl⟩ := ht
      let f : L.F (pt (front e s)) →ₗ[ℤ] Y := c s
      let a : Co (dualSystem L Y) q :=
        Pi.single (back e s) (f.comp (along L e s).symm.toAddMonoidHom.toIntLinearMap)
      have he : a (back e s) = f.comp (along L e s).symm.toAddMonoidHom.toIntLinearMap :=
        Pi.single_eq_same _ _
      refine ⟨a,?_,?_⟩
      · intro hn
        refine ⟨(prefix_nodes e hs).2.2.1.symm,?_⟩
        have hne : c s ≠ 0 := by
          intro h0
          apply hn
          rw [he,show f = 0 from h0]
          rfl
        exact fun hi => (hc s hs hne).2 (inside_of_last hB
          (show simplex h (back e s) from simplex_interval hs _ _ _) hs
          (prefix_nodes e hs).2.2.2.symm.subset hi)
      intro r hr h1 h2
      obtain rfl := split_simplex e hr hs h1 h2
      change (show L.F (pt (front e r)) →ₗ[ℤ] Y from raiseCo L e (front e r) a r) = f
      ext x
      rw [raise_eval,spike_self,he]
      change f ((along L e r).symm (along L e r x)) = _
      rw [AddEquiv.symm_apply_apply]
    exact ⟨0,fun hn => (hn rfl).elim,fun s hs h1 h2 => (ht ⟨s,hs,h1,h2⟩).elim⟩
  choose a ha using aux
  refine ⟨fun t => a t t,fun t _ => (ha t).1,?_⟩
  intro s hs
  by_cases hf : front e s = u
  · have H := (ha (back e s)).2 s hs hf rfl
    rw [← H]
    apply LinearMap.ext
    intro x
    rw [raise_eval,raise_eval]
  rw [raise_off e _ _ hf]
  exact (Classical.byContradiction fun hn => hf (prefix_eq e hu hs (hc s hs hn).1)).symm

/-- Constant-coefficient cohomology on the open star, relative to B.
The test at the top uses evaluation on w, except at a face in A. -/
def starTest (h : Triangulation K X) (A B : Set X) (w : ZChain X n) : Prop :=
  ∀ (Z : Type v) [AddCommGroup Z] {p} (u : S X p), flag h u →
    ∀ k, k+1 ≤ n → ∀ a : Co (trivialSystem X Z) (k+1),
    (∀ t, simplex h t → a t ≠ 0 → lastFace h u ⊆ lastFace h t ∧ ¬inside B t) →
    (∀ s, simplex h s → δ (trivialSystem X Z) a s = 0) →
    (∀ e : k+1=n, ¬inside A u →
      (∑ s ∈ w.support, w s • (show Z from a (interval s 0 (k+1) (by omega)))) = 0) →
    ∃ b : Co (trivialSystem X Z) k,
      (∀ t, simplex h t → b t ≠ 0 → lastFace h u ⊆ lastFace h t ∧ ¬inside B t) ∧
      ∀ s, simplex h s → δ (trivialSystem X Z) b s = a s

lemma raise_top (w : ZChain X n) (u : S X p) (e : p+q=n)
    (a : Co (dualSystem L Y) q)
    (hz : ∀ x, pairing L a (cap L e (spike L u x) w) = 0) :
    (∑ s ∈ w.support, w s • (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u a s)) = 0 := by
  ext x
  rw [LinearMap.sum_apply,LinearMap.zero_apply]
  have H := hz x
  unfold cap Finsupp.sum at H
  rw [map_sum] at H
  simp only [map_zsmul] at H
  exact H

lemma raise_signed (e : p+q=n) (u : S X p) (a : Co (dualSystem L Y) q) (m : ℤ)
    (s : S X n) : raiseCo L e u (m • a) s = m • raiseCo L e u a s := by
  apply LinearMap.ext
  intro x
  change (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u (m • a) s) x =
    m • (show L.F (pt u) →ₗ[ℤ] Y from raiseCo L e u a s) x
  rw [raise_eval,raise_eval,Pi.smul_apply]
  rfl

theorem upper_exact {A B : Set X} {w : ZChain X n}
    (hf : K.faces.Finite) (hB : faceClosed h B) (H : starTest.{v} h A B w)
    {u : S X p} (hu : flag h u) (hle : p+(q+1) ≤ n)
    (a : Co (dualSystem L Y) (q+1)) (ha : upper h (lastFace h u) B a)
    (hδ : ∀ t, simplex h t → common h t = lastFace h u → δ (dualSystem L Y) a t = 0)
    (htop : ∀ e : p+(q+1)=n, ¬inside A u → ∀ x,
      pairing L a (cap L e (spike L u x) w) = 0) :
    ∃ b : Co (dualSystem L Y) q, upper h (lastFace h u) B b ∧
      ∀ t, simplex h t → common h t = lastFace h u →
        ((-1 : ℤ)^p • δ (dualSystem L Y) b) t = a t := by
  let Z := L.F (pt u) →ₗ[ℤ] Y
  let e : p+(q+1)=p+q+1 := by omega
  let a' := raiseCo L e u a
  have hs (s) (hss : simplex h s) (hn : a' s ≠ 0) :=
    raise_support e h u a (fun t ht hi => Classical.byContradiction
      (fun he => (ha t ht he).2 hi)) s hss hn
  have hzero (s : S X (p+q+1+1)) (hss : simplex h s) :
      δ (trivialSystem X Z) a' s = 0 := by
    rw [show δ (trivialSystem X Z) a' s = _ from raise_delta hu ha s hss]
    let e' : p+(q+2)=p+q+1+1 := by omega
    by_cases he : front e' s = u
    · have hm := (prefix_nodes e' hss).2.2.1
      rw [he] at hm
      have hd := hδ (back e' s) (simplex_interval hss _ _ _) hm.symm
      suffices h : raiseCo L e' u (δ (dualSystem L Y) a) s = 0 by rw [h,smul_zero]
      apply LinearMap.ext
      intro x
      rw [raise_eval,hd]
      rfl
    rw [raise_off e' _ _ he,smul_zero]
  have heval (he : p+q+1=n) (hi : ¬inside A u) :
      (∑ s ∈ w.support, w s • (show Z from a' (interval s 0 (p+q+1) (by omega)))) = 0 := by
    subst n
    refine Eq.trans (Finset.sum_congr rfl ?_) (raise_top w u e a (htop e hi))
    intro s _
    exact congrArg (fun t => w s • (show Z from a' t)) (interval_self s)
  obtain ⟨b,hb,hdb⟩ := H Z u hu (p+q) hle a' (fun s h1 h2 => (hs s h1 h2).2) hzero heval
  obtain ⟨c,hc,hfc⟩ := focus_flag (R := visible h (lastFace h u) B) hf hu (fun _ h => h.1)
    b (fun t ht hn => (visible_iff hB ht).mpr (hb t ht hn)) (by
      intro s hss hn
      rw [hdb s hss] at hn
      exact ⟨(hs s hss hn).1,(visible_iff hB hss).mpr (hs s hss hn).2⟩)
  obtain ⟨d,hd,hdc⟩ := lower_cochain (L := L) (Y := Y) (q := q) rfl hu c
    (fun s hss hn => ⟨(hfc s hss hn).1,((visible_iff hB hss).mp (hfc s hss hn).2).2⟩) hB
  refine ⟨d,hd,raise_inj e hu ?_⟩
  intro s hss
  rw [raise_signed,← raise_delta hu hd s hss]
  have hd' := delta_at_face (trivialSystem X Z) hss (a := raiseCo L rfl u d) (b := c)
    (fun t ht _ => hdc t ht)
  rw [hd',hc,hdb s hss]

end Lift

section Orthogonality
variable {L} {Y : Type v} [AddCommGroup Y] {B : Set X} {F : Finset V}

lemma dual_boundary (a : Co (dualSystem L Y) n) (s : S X (n+1)) (x : L.F (pt s)) :
    (show L.F (pt s) →ₗ[ℤ] Y from δ (dualSystem L Y) a s) x =
      pairing L a (d L n (incl L s x)) := by
  rw [pairing_d,pairing_incl]

lemma upper_annihilate (b : Co (dualSystem L Y) q) (hb : upper h F B b)
    (y : Cn L (q+1)) (hy : chains h y) (hd : filtered L h B (F.card+1) (d L q y)) :
    pairing L (δ (dualSystem L Y) b) y = 0 := by
  rw [← pairing_d]
  apply pairing_zero
  intro s hs
  by_contra hn
  have ht : simplex h s := Classical.byContradiction fun he => hs (chains_boundary hy s he)
  obtain ⟨he,hi⟩ := hb s ht hn
  exact hs (hd _ hi (by rw [he]; omega))

lemma upper_off (b : Co (dualSystem L Y) q) (hb : upper h F B b)
    (t : S X (q+1)) (ht : simplex h t) (hn : δ (dualSystem L Y) b t ≠ 0) :
    common h t ⊆ F ∧ ¬inside B t := by
  have H : ∃ i, b (face i t) ≠ 0 := by
    by_contra! he
    apply hn
    exact Finset.sum_eq_zero fun i _ => row_zero b t i (he i)
  obtain ⟨i,hi⟩ := H
  obtain ⟨hm,ho⟩ := hb _ (simplex_face ht i) hi
  exact ⟨(common_face h t i).trans hm.subset,fun h => ho fun u => h (faceInclusion i u)⟩

theorem test_upper {A : Set X} {w : ZChain X n}
    (hf : K.faces.Finite) (hB : faceClosed h B) (H : starTest.{v} h A B w)
    {u : S X p} (hu : flag h u) (hle : p+(q+1) ≤ n)
    (a : Co (dualSystem L Y) (q+1)) (ha : upper h (lastFace h u) B a)
    (hδ : ∀ t, simplex h t → common h t = lastFace h u → δ (dualSystem L Y) a t = 0)
    (htop : ∀ e : p+(q+1)=n, ¬inside A u → ∀ x,
      pairing L a (cap L e (spike L u x) w) = 0)
    (y : Cn L (q+1)) (hy : chains h y) (hlo : filtered L h B (p+1) y)
    (hd : filtered L h B (p+2) (d L q y)) : pairing L a y = 0 := by
  obtain ⟨b,hb,he⟩ := upper_exact hf hB H hu hle a ha hδ htop
  have h0 := upper_annihilate b hb y hy (by rw [flag_card hu]; exact hd)
  have h1 : pairing L a y = (-1 : ℤ)^p • pairing L (δ (dualSystem L Y) b) y := by
    rw [← DirectSum.sum_support_of y,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hn := DFinsupp.mem_support_iff.mp ht
    have hs : simplex h t := Classical.byContradiction fun H => hn (hy _ H)
    change pairing L a (incl L t (y t)) = _ • pairing L _ (incl L t (y t))
    rw [pairing_incl,pairing_incl]
    by_cases hm : common h t = lastFace h u
    · rw [← he t hs hm]; rfl
    have hz : a t = 0 := Classical.byContradiction fun h => hm (ha _ hs h).1
    have hz' : δ (dualSystem L Y) b t = 0 := by
      by_contra hc
      obtain ⟨hsub,hi⟩ := upper_off b hb t hs hc
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hm⟩)
      rw [flag_card hu] at hlt
      exact hn (hlo _ hi hlt)
    rw [hz,hz']
    change (0 : Y) = (-1 : ℤ)^p • (0 : Y)
    rw [smul_zero]
  rw [h1,h0,smul_zero]

def oneBlock (h : Triangulation K X) (F : Finset V) (y : Cn L n) :=
  chains h y ∧ ∀ s, common h s ≠ F → y s = 0

def projected (L : System.{0,v} X) (_e : p+q ≤ n)
    (a : Co L p) (w : ZChain X n) : Cn L q :=
  if hh : p+q=n then cap L hh a w else 0

def blockRelations (h : Triangulation K X) (F : Finset V) (L : System.{0,v} X)
    (A B : Set X) (w : ZChain X n) (e : p+q ≤ n) : Submodule ℤ (Cn L q) where
  carrier := Set.ofPred fun y => ∃ (b : Co L p) (z : Cn L (q+1)),
    vanishes L A b ∧ oneBlock h F z ∧
    ∀ t, ¬inside B t → common h t = F → y t = d L q z t + projected L e b w t
  zero_mem' := by
    refine ⟨0,0,fun _ _ => rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro t _ _
    have h0 : projected L e 0 w = 0 := by unfold projected; split; exact cap_zero _ _ _; rfl
    rw [h0,map_zero,DFinsupp.zero_apply,add_zero]
  add_mem' := by
    rintro x y ⟨a,u,ha,hu,hx⟩ ⟨b,v,hb,hv,hy⟩
    refine ⟨a+b,u+v,fun t ht => by simp [ha t ht,hb t ht],⟨chains_add hu.1 hv.1,?_⟩,?_⟩
    · intro t ht
      rw [DFinsupp.add_apply,hu.2 t ht,hv.2 t ht,add_zero]
    intro t ht he
    have hp : projected L e (a+b) w = projected L e a w + projected L e b w := by
      unfold projected
      split
      · exact cap_add L _ a b w
      · rw [add_zero]
    rw [hp,map_add,DFinsupp.add_apply,hx t ht he,hy t ht he,
      DFinsupp.add_apply,DFinsupp.add_apply,add_add_add_comm]
  smul_mem' := by
    rintro m x ⟨a,u,ha,hu,hx⟩
    refine ⟨m • a,m • u,fun t ht => by simp [ha t ht],⟨?_,?_⟩,?_⟩
    · intro t ht; rw [DFinsupp.smul_apply,hu.1 t ht,smul_zero]
    · intro t ht; rw [DFinsupp.smul_apply,hu.2 t ht,smul_zero]
    intro t ht he
    have hp : projected L e (m • a) w = m • projected L e a w := by
      unfold projected
      split
      · unfold cap Finsupp.sum
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro s _
        simp only [term_eq,Pi.smul_apply,map_zsmul,smul_comm m (w s)]
      · rw [smul_zero]
    rw [hp,map_zsmul,DFinsupp.smul_apply,hx t ht he,smul_add,DFinsupp.smul_apply,
      DFinsupp.smul_apply]

theorem belongs_block {A : Set X} {w : ZChain X n}
    (hf : K.faces.Finite) (hB : faceClosed h B) (H : starTest.{v} h A B w)
    {u : S X p} (hu : flag h u) (hle : p+(q+1) ≤ n)
    (y : Cn L (q+1)) (hy : chains h y) (hlo : filtered L h B (p+1) y)
    (hd : filtered L h B (p+2) (d L q y)) :
    y ∈ blockRelations h (lastFace h u) L A B w hle := by
  let F := lastFace h u
  let R := blockRelations h F L A B w hle
  let E := dualSystem L (Cn L (q+1) ⧸ R)
  let a : Co E (q+1) := fun t => R.mkQ.comp (incl L t)
  have hp (z : Cn L (q+1)) : pairing L a z = R.mkQ z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add,hy,hz]
    | of s x => exact pairing_incl L a s x
  have ha : upper h F B a := by
    intro t _ hn
    by_contra H
    apply hn
    change R.mkQ.comp (incl L t) = 0
    ext x
    change R.mkQ (incl L t x) = 0
    apply (Submodule.Quotient.mk_eq_zero R).mpr
    refine ⟨0,0,fun _ _ => rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro s hs he
    have h0 : projected L hle 0 w = 0 := by unfold projected; split; exact cap_zero _ _ _; rfl
    have ne : s ≠ t := by rintro rfl; exact H ⟨he,hs⟩
    rw [h0,map_zero,DFinsupp.zero_apply,add_zero]
    exact DirectSum.of_eq_of_ne _ _ _ ne
  have hδ (t : S X (q+2)) (ht : simplex h t) (hm : common h t = F) : δ E a t = 0 := by
    change (show L.F (pt t) →ₗ[ℤ] Cn L (q+1) ⧸ R from δ E a t) = 0
    ext x
    rw [dual_boundary,hp,LinearMap.zero_apply]
    apply (Submodule.Quotient.mk_eq_zero R).mpr
    refine ⟨0,incl L t x,fun _ _ => rfl,⟨incl_chains ht _,?_⟩,?_⟩
    · intro s hs
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => hs (e.symm ▸ hm))
    intro s _ _
    have h0 : projected L hle 0 w = 0 := by unfold projected; split; exact cap_zero _ _ _; rfl
    rw [h0,DFinsupp.zero_apply,add_zero]
  have htop (e : p+(q+1)=n) (hi : ¬inside A u) (x : L.F (pt u)) :
      pairing L a (cap L e (spike L u x) w) = 0 := by
    rw [hp]
    apply (Submodule.Quotient.mk_eq_zero R).mpr
    refine ⟨spike L u x,0,fun s hs => spike_off _ _ (fun he => hi (he ▸ hs)),
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro s _ _
    unfold projected
    rw [dite_eq_left e,map_zero,DFinsupp.zero_apply,zero_add]
  apply (Submodule.Quotient.mk_eq_zero R).mp
  change R.mkQ y = 0
  rw [← hp]
  exact test_upper hf hB H hu hle a ha hδ htop y hy hlo hd

lemma exists_prefix (h : Triangulation K X) (F : Finset V) (hF : F ∈ K.faces)
    (hc : F.card = p+1) : ∃ u : S X p, flag h u ∧ lastFace h u = F := by
  obtain ⟨T,_,hT,hG,hL⟩ := extend_nodes (Finset.empty_subset F) (T := ∅) rfl
    (by simp) (by simp)
  obtain ⟨u,hu,he⟩ := realize_nodes h _ (hT.trans hc)
    (fun G hg => ⟨K.down hF (hG _ hg).2,(hG _ hg).1⟩) hL
  have hs := (hG _ (he ▸ last_node h u)).2
  have hf := flag_of_rank hu ((Finset.card_le_card hs).trans hc.le)
  exact ⟨u,hf,Finset.eq_of_subset_of_card_le hs (by rw [flag_card hf,hc])⟩

theorem blocks_of_star {A : Set X} {w : ZChain X n}
    (hf : K.faces.Finite) (hB : faceClosed h B) (H : starTest.{v} h A B w)
    (L : System.{0,v} X) (hw : oriented h w) (hdim : ∀ {k} {s : S X k}, simplex h s →
      (common h s).card + k ≤ n + 1) :
    lowerBlocks (n := n) L h B ∧ topBlocks L h A B w := by
  constructor
  · intro p q e r hr hrp y hy hlo hd
    apply patch_lower L hf r y hy
    intro F hF hc
    obtain ⟨u,hu,hf'⟩ := exists_prefix (p := r-1) h F hF (by omega)
    have hlt : r-1+(q+1) < n := by omega
    have hy' := belongs_block hf hB H hu hlt.le y hy
      (by rw [show r-1+1 = r by omega]; exact hlo)
      (by rw [show r-1+2 = r+1 by omega]; exact hd)
    rw [hf'] at hy'
    obtain ⟨a,z,_,hz,he⟩ := hy'
    refine ⟨z,hz.1,fun t _ => hz.2 t,?_⟩
    intro t ht hm
    have hh := he t ht hm
    unfold projected at hh
    rw [dite_eq_right hlt.ne,DFinsupp.zero_apply,add_zero] at hh
    exact hh.symm
  intro p q e y hy hlo hd
  apply patch_top L e hw y hy
  intro F hF hc
  obtain ⟨u,hu,hf'⟩ := exists_prefix h F hF hc
  have hy' := belongs_block hf hB H hu e.le y hy hlo hd
  rw [hf'] at hy'
  obtain ⟨a,z,ha,hz,he⟩ := hy'
  have hzero : z = 0 := by
    ext t
    by_cases ht : simplex h t
    · apply hz.2
      intro hm
      have := hdim ht
      rw [hm,hc] at this
      omega
    exact hz.1 t ht
  refine ⟨a,ha,?_⟩
  intro t ht hm
  have hh := he t ht hm
  unfold projected at hh
  rw [dite_eq_left e,hzero,map_zero,DFinsupp.zero_apply,zero_add] at hh
  exact hh.symm

end Orthogonality

theorem duality_of_stars
    (localProof : ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
      K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
      ∀ z : ZChain M M.dim, fundamental (bd M) z →
      ∀ w : ZChain M M.dim, oriented h w → relCycle (bd M) w → relZero (bd M) (w-z) →
      ∀ A B : Set M, (A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) →
      starTest.{v} h A B w) : statement.{v} := by
  apply duality_of_local
  intro M _ V K hf h hp z hz w hw hc hr E A B hAB
  have hB : faceClosed h B := by
    rcases hAB with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact fun _ hx => hx.elim
    exact boundary_subcomplex M h
  exact ⟨front_calculation M h hz hw hc hr E hAB,blocks_of_star hf hB
    (localProof M K hf h hp z hz w hw hc hr A B hAB) E hw (fun hs => rank_bound M hs)⟩

section Integer
variable {C : Set X} {Z : Type v} [AddCommGroup Z]

abbrev generator (s : S X n) : ZChain X n := Finsupp.single s 1

lemma supported_map (f : ZChain X n →ₗ[ℤ] ZChain X p) (x : ZChain X n)
    (hf : ∀ s ∈ x.support, supported C (f (generator s))) : supported C (f x) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := map_support f x ht
  exact hf s hs t ht

lemma integralD_supported {x : ZChain X (n+1)} (hx : supported C x) :
    supported C (integralD X n x) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := map_support _ _ ht
  obtain ⟨i,rfl⟩ := integralD_support s ht
  exact fun u => hx s hs (faceInclusion i u)

lemma section_of_adjustment (k : ℕ) (hv : ∀ j ≤ k, ∀ x : ZChain X j,
    relCycle C x → relZero C x) (f : ZChain X k →ₗ[ℤ] ZChain X k)
    (hf : ∀ x, relCycle C (f x)) (he : ∀ x, relCycle C x → supported C (x-f x)) :
    ∃ T : ZChain X k →ₗ[ℤ] ZChain X (k+1),
      (∀ x, supported C x → supported C (T x)) ∧
      ∀ x, relCycle C x → supported C (x-integralD X k (T x)) := by
    have H (s : S X k) : ∃ y : ZChain X (k+1), (inside C s → y = 0) ∧
        supported C (f (generator s)-integralD X k y) := by
      by_cases hi : inside C s
      · have h1 := sup_single hi 1
        have hr : relCycle C (generator s) := by
          cases k with
          | zero => trivial
          | succ j => exact integralD_supported h1
        refine ⟨0,fun _ => rfl,?_⟩
        rw [map_zero,sub_zero,← sub_sub_cancel (generator s) (f (generator s))]
        exact sup_sub h1 (he _ hr)
      obtain ⟨y,hy⟩ := hv k le_rfl _ (hf (generator s))
      exact ⟨y,fun h => (hi h).elim,hy⟩
    choose g hg using H
    let T := Finsupp.linearCombination ℤ g
    have ht (s : S X k) : T (generator s) = g s := by
      rw [show T = Finsupp.linearCombination ℤ g from rfl,generator,
        Finsupp.linearCombination_single,one_smul]
    refine ⟨T,fun x hx => supported_map T x (fun s hs => ?_),fun x hx => ?_⟩
    · rw [ht,(hg s).1 (hx s hs)]
      exact sup_zero
    have H' := supported_map (f-(integralD X k).comp T) x (C := C)
      (fun s _ => by rw [LinearMap.sub_apply,LinearMap.comp_apply,ht]; exact (hg s).2)
    rw [LinearMap.sub_apply,LinearMap.comp_apply] at H'
    have hn := sup_sub (sup_zero (A := C) (n := k)) H'
    have hsum := sup_sub (he x hx) hn
    rwa [show x-f x-(0-(f x-integralD X k (T x))) = x-integralD X k (T x) by abel] at hsum

/-- A linear section of the relative boundary on cycles through degree k.
Choosing fillers on individual generators avoids any divisibility hypothesis. -/
lemma relative_section (k : ℕ) (hv : ∀ j ≤ k, ∀ x : ZChain X j,
    relCycle C x → relZero C x) :
    ∃ T : ZChain X k →ₗ[ℤ] ZChain X (k+1),
      (∀ x, supported C x → supported C (T x)) ∧
      ∀ x, relCycle C x → supported C (x-integralD X k (T x)) := by
  induction k with
  | zero =>
    apply section_of_adjustment _ hv (LinearMap.id)
    · exact fun _ => trivial
    intro x _
    rw [LinearMap.id_apply,sub_self]
    exact sup_zero
  | succ k ih =>
    obtain ⟨T,hT,ht⟩ := ih (fun j hj => hv j (by omega))
    apply section_of_adjustment _ hv (LinearMap.id - T.comp (integralD X k))
    · intro x
      change supported C (integralD X k (x-T (integralD X k x)))
      rw [map_sub]
      apply ht
      cases k with
      | zero => trivial
      | succ m =>
        change supported C (integralD X m (integralD X (m+1) x))
        rw [integralD_squared]
        exact sup_zero
    intro x hx
    rw [LinearMap.sub_apply,LinearMap.id_apply,sub_sub_cancel]
    exact hT _ hx

def value (a : Co (trivialSystem X Z) n) : ZChain X n →ₗ[ℤ] Z :=
  Finsupp.linearCombination ℤ a

lemma value_one (a : Co (trivialSystem X Z) n) (s : S X n) :
    value a (generator s) = a s := by
  rw [value,generator,Finsupp.linearCombination_single,one_smul]

lemma value_delta (a : Co (trivialSystem X Z) n) (s : S X (n+1)) :
    value a (integralD X n (generator s)) = δ (trivialSystem X Z) a s := by
  rw [generator,integralD_one,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,show value a (Finsupp.single (face i s) 1) = _ from value_one a (face i s)]
  rfl

lemma value_supported {a : Co (trivialSystem X Z) n} (ha : vanishes (trivialSystem X Z) C a)
    {x : ZChain X n} (hx : supported C x) : value a x = 0 := by
  rw [basis_expansion x,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_zsmul,show value a (Finsupp.single s 1) = _ from value_one a s,
    ha s (hx s hs),smul_zero]

lemma value_boundary {a : Co (trivialSystem X Z) n} (ha : cocycle (trivialSystem X Z) C a)
    {x : ZChain X n} (hx : relZero C x) : value a x = 0 := by
  obtain ⟨w,hw⟩ := hx
  have he := value_supported ha.1 hw
  change value a (x-integralD X n w) = 0 at he
  rw [map_sub] at he
  rw [sub_eq_zero.mp he,basis_expansion w,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_zsmul,map_zsmul,show value a (integralD X n (Finsupp.single s 1)) = _
    from value_delta a s,ha.2]
  exact smul_zero _

lemma primitive_of_evaluation (k : ℕ) (hv : ∀ j ≤ k, ∀ x : ZChain X j,
    relCycle C x → relZero C x) {a : Co (trivialSystem X Z) (k+1)}
    (ha : cocycle (trivialSystem X Z) C a)
    (he : ∀ x : ZChain X (k+1), relCycle C x → value a x = 0) :
    ∃ b : Co (trivialSystem X Z) k, vanishes (trivialSystem X Z) C b ∧
      δ (trivialSystem X Z) b = a := by
  obtain ⟨T,hT,ht⟩ := relative_section k hv
  let b : Co (trivialSystem X Z) k := fun s => value a (T (generator s))
  have H : value b = (value a).comp T := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact value_one b s
  refine ⟨b,fun t hh => value_supported ha.1 (hT _ (sup_single hh _)),?_⟩
  funext s
  rw [← value_delta,H,LinearMap.comp_apply]
  have hc : relCycle C (integralD X k (generator s)) := by
    cases k with
    | zero => trivial
    | succ k =>
      change supported C (integralD X k (integralD X (k+1) (generator s)))
      rw [integralD_squared]
      exact sup_zero
  have hr : relCycle C (generator s - T (integralD X k (generator s))) := by
    change supported C (integralD X k _)
    rw [map_sub]
    exact ht _ hc
  have h1 := he _ hr
  rw [map_sub,value_one] at h1
  exact (sub_eq_zero.mp h1).symm

def antistar (h : Triangulation K X) (F : Finset V) : Set X :=
  Set.ofPred fun x => ∃ v ∈ F, (h.symm x).val v = 0

lemma antistar_closed_faces (h : Triangulation K X) (F : Finset V) {B : Set X}
    (hb : faceClosed h B) : faceClosed h (antistar h F ∪ B) := by
  intro x hx y hy
  rcases hx with ⟨v,hv,hx⟩|hx
  · exact .inl ⟨v,hv,hy v hx⟩
  exact .inr (hb _ hx _ hy)

lemma inside_star_iff {F : Finset V} {B : Set X} (hb : faceClosed h B)
    {s : S X n} (hs : simplex h s) :
    ¬inside (antistar h F ∪ B) s ↔ F ⊆ lastFace h s ∧ ¬inside B s := by
  constructor
  · intro hn
    refine ⟨fun v hv => ?_,fun hi => hn fun t => Or.inr (hi t)⟩
    by_contra he
    exact hn fun t => Or.inl ⟨v,hv,coords_zero hs he t⟩
  rintro ⟨hf,hn⟩ hi
  rcases hi (.single (Fin.last n)) with ⟨v,hv,h0⟩|h0
  · rw [last_coords hs] at h0
    exact (bary_pos (hf hv)).ne' h0
  apply hn
  intro t
  apply hb _ h0
  intro v hv
  rw [last_coords hs] at hv
  exact coords_zero hs (fun h => (bary_pos h).ne' hv) t

def integralLocal (C : Set X) (P : Prop) (w : ZChain X n) :=
  (∀ k < n, ∀ y : ZChain X k, relCycle C y → relZero C y) ∧
  ∀ y : ZChain X n, relCycle C y → relZero C y ∨ (P ∧ ∃ m : ℤ, relZero C (y-m • w))

lemma evaluate_local {P : Prop} {w : ZChain X n} (H : integralLocal C P w)
    {a : Co (trivialSystem X Z) n} (ha : cocycle (trivialSystem X Z) C a)
    (h0 : P → value a w = 0) (y : ZChain X n) (hy : relCycle C y) : value a y = 0 := by
  rcases H.2 y hy with h|⟨hp,m,hm⟩
  · exact value_boundary ha h
  have h := value_boundary ha hm
  rwa [map_sub,map_zsmul,h0 hp,smul_zero,sub_zero] at h

theorem star_of_integral {A B : Set X} {w : ZChain X n} (hw : oriented h w)
    (hB : faceClosed h B)
    (H : ∀ {p} (u : S X p), flag h u →
      integralLocal (antistar h (lastFace h u) ∪ B) (¬inside A u) w) :
    starTest.{v} h A B w := by
  intro Z _ p u hu k hk a ha hδ htop
  let C := antistar h (lastFace h u) ∪ B
  have hC : faceClosed h C := antistar_closed_faces _ _ hB
  have hac : flagCocycle h (trivialSystem X Z) C a := by
    refine ⟨?_,hδ⟩
    intro t ht hi
    exact Classical.byContradiction fun hn => ((inside_star_iff hB ht).mpr (ha _ ht hn)) hi
  obtain ⟨c,hc,hca⟩ := lift_cocycle (coFilling_of_faceClosed hC _) _ hac
  have hv (j) (hj : j ≤ k) := (H u hu).1 j (by omega)
  have he (x : ZChain X (k+1)) (hx : relCycle C x) : value c x = 0 := by
    rcases hk.lt_or_eq with hlt|he
    · exact value_boundary hc ((H u hu).1 _ hlt x hx)
    subst n
    refine evaluate_local (H u hu) hc ?_ x hx
    intro hi
    refine Eq.trans ?_ (htop rfl hi)
    change (∑ s ∈ w.support, w s • (show Z from c s)) = _
    apply Finset.sum_congr rfl
    intro s hs
    rw [interval_self,hca _ (of_flag ((hw.1 _).mp hs))]
  obtain ⟨b,hb,hdb⟩ := primitive_of_evaluation k hv hc he
  refine ⟨b,fun s hs hn => (inside_star_iff hB hs).mp (fun hi => hn (hb _ hi)),?_⟩
  intro s hs
  rw [hdb,hca _ hs]

end Integer

def starHomology : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
    K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
    ∀ z : ZChain M M.dim, fundamental (bd M) z →
    ∀ w : ZChain M M.dim, oriented h w → relCycle (bd M) w → relZero (bd M) (w-z) →
    ∀ A B : Set M, (A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) →
    ∀ {p} (u : S M p), flag h u →
      integralLocal (antistar h (lastFace h u) ∪ B) (¬inside A u) w

theorem duality_of_star_homology (H : starHomology) : statement.{v} := by
  apply duality_of_stars
  intro M _ V K hf h hp z hz w hw hc hr A B hAB
  apply star_of_integral hw _ (H M K hf h hp z hz w hw hc hr A B hAB)
  rcases hAB with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact fun _ hx => hx.elim
  exact boundary_subcomplex M h
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202.LocalOrientation
open HomologicalComplex CategoryTheory.Limits

section LocalGroups
variable (C : Set X)

abbrev relK := nonnegative ℤ ℤ (subPair C)
abbrev projK := projection (chainFunctor ℤ ℤ) (subPair C)

lemma proj_zero (x : ZChain X n) :
    (projK C).f n x = 0 ↔ supported C x := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ (subPair C) n
  rw [← e.map_eq_zero_iff,he,sup_iff]
  constructor
  · intro h s hs
    exact congrArg (fun f : Outside (subPair C) n →₀ ℤ => f ⟨s,hs⟩) h
  · intro h
    ext s
    exact h _ s.property

lemma proj_surj (k : ℕ) : Function.Surjective ((projK C).f k) := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ (subPair C) k
  intro x
  obtain ⟨z,hz⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ (subPair C) k (e x)
  exact ⟨z,e.injective ((he z).trans hz)⟩

lemma proj_boundary (x : ZChain X (n+1)) :
    (relK C).d (n+1) n ((projK C).f (n+1) x) = (projK C).f n (integralD X n x) :=
  congrArg (fun f => f.hom x) ((projK C).comm (n+1) n)

lemma relZero_of_vanish (H : IsZero (relativeHomology ℤ ℤ (subPair C) (n : ℤ)))
    (x : ZChain X n) (hx : relCycle C x) : relZero C x := by
  have H' : (relK C).ExactAt n := by
    rw [exactAt_iff_isZero_homology]
    apply ((relK C).extendHomologyIso (degreeEmbedding 0) (j := n) (j' := (n : ℤ)) (by change 0 + (n : ℤ) = _; simp)).isZero_iff.mp
    exact ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      (relativeExtensionIso ℤ (subPair C))).isZero_iff.mp H
  rw [exactAt_iff' _ (n+1) n (n-1) (by simp) (by cases n <;> simp),ShortComplex.moduleCat_exact_iff] at H'
  have hc : (relK C).d n (n-1) ((projK C).f n x) = 0 := by
    cases n with
    | zero =>
      rw [Nat.zero_sub,(relK C).shape _ _ (by simp)]
      rfl
    | succ k =>
      rw [Nat.succ_sub_one,proj_boundary]
      exact (proj_zero C _).mpr hx
  obtain ⟨y,hy⟩ := H' _ hc
  obtain ⟨w,rfl⟩ := proj_surj C _ y
  refine ⟨w,(proj_zero C _).mp ?_⟩
  change (projK C).f n (x-integralD X n w) = 0
  rw [map_sub,← proj_boundary]
  exact sub_eq_zero.mpr hy.symm

def ambientInterior {E : Type} [TopologicalSpace E] (T : Set E) (z : T) :
    OpenPartialHomeomorph (↥T) E where
  toFun := Subtype.val
  invFun y := if h : y ∈ T then ⟨y,h⟩ else z
  source := Subtype.val ⁻¹' interior T
  target := interior T
  map_source' := fun _ h => h
  map_target' := by
    intro y hy
    rw [dite_eq_left (interior_subset hy)]
    exact hy
  left_inv' := by
    intro y _
    rw [dite_eq_left y.property]
  right_inv' := by
    intro y hy
    rw [dite_eq_left (interior_subset hy)]
  open_source := isOpen_interior.preimage continuous_subtype_val
  open_target := isOpen_interior
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply continuousOn_id.congr
    intro y hy
    simp [interior_subset hy]

lemma interior_group (M : PLManifold) (y : M) (hy : y ∉ bd M) (k : ℕ) (hk : k < M.dim) :
    IsZero (LocalGroup ℤ M y k) := by
  have := M.data.hausdorff
  obtain ⟨c,hc,h⟩ := M.data.covers y
  have hi : (c y).val ∈ interior (modelSet M.dim M.kind) :=
    Classical.byContradiction fun hn => hy ⟨c,hc,h,hn⟩
  let d := c.trans (ambientInterior _ (c y))
  let e : Euclidean M.dim ≃ₜ Coordinate M.dim :=
    (Homeomorph.Set.univ (Euclidean M.dim)).symm
  let f := d.trans e.toOpenPartialHomeomorph
  have hm : y ∈ f.source := ⟨⟨h,hi⟩,Set.mem_univ _⟩
  apply (partialHomeomorphLocalHomologyIso ℤ f ⟨y,hm⟩ k).isZero_iff.mpr
  apply ((relativeHomologyFunctor ℤ ℤ (k : ℤ)).mapIso
    (localPairIsoOfHomeomorph (coordinateTranslation M.dim (f y)) (f y))).isZero_iff.mpr
  change IsZero (LocalGroup ℤ (Coordinate M.dim) (coordinateTranslation M.dim (f y) (f y)) k)
  rw [coordinateTranslation_center]
  generalize M.dim = m at hk ⊢
  cases m with
  | zero => omega
  | succ m => exact (localEuclideanPositive ℤ m k).2 hk.ne

end LocalGroups

section Deformation
open P202Specs.PrismHomotopy P202.PrismHomotopy
variable {C : Set X}

structure Motion (C : Set X) where
  run : C(unitInterval × X, X)
  init : ∀ x, run (0,x) = x
  keep : ∀ t, ∀ x ∈ C, run (t,x) ∈ C

def Motion.finish (H : Motion C) : C(X,X) :=
  ⟨fun x => H.run (1,x),H.run.continuous.comp (continuous_const.prodMk continuous_id)⟩

def Motion.map (H : Motion C) : subPair C ⟶ subPair C :=
  ⟨TopCat.ofHom H.finish,H.keep 1⟩

def Motion.pair (H : Motion C) : PairHomotopy (𝟙 (subPair C)) H.map where
  homotopy := { toContinuousMap := H.run, map_zero_left := H.init, map_one_left := fun _ => rfl }
  preserves := fun t x => H.keep t _ x.property

def Motion.pr (H : Motion C) (k : ℕ) : ZChain X k →ₗ[ℤ] ZChain X (k+1) :=
  ((chainPrism ℤ ℤ H.pair.homotopy).hom k (k+1)).hom

lemma Motion.pr_supported (H : Motion C) {x : ZChain X n} (hx : supported C x) :
    supported C (H.pr n x) := by
  obtain ⟨w,rfl⟩ := include_lift hx
  have E := congrArg (fun f => f.hom w) (chainPrism_subspace ℤ ℤ H.pair n (n+1))
  exact (show H.pr n (includeChain C n w) =
    includeChain C (n+1) (((chainPrism ℤ ℤ (restrictHomotopy H.pair)).hom n (n+1)).hom w)
    from E).symm ▸ include_supported C _

lemma Motion.formula (H : Motion C) {x : ZChain X n} (hx : relCycle C x) :
    supported C (pushZ H.finish n x - integralD X n (H.pr n x) - x) := by
  let P := chainPrism ℤ ℤ H.pair.homotopy
  have hi (k) (z : ZChain X k) :
      (chainMap ℤ ℤ (𝟙 (TopCat.of X))).f k z = z := by
    change ((chainFunctor ℤ ℤ).map (𝟙 (TopCat.of X))).f k z = _
    rw [CategoryTheory.Functor.map_id]; rfl
  cases n with
  | zero =>
    have E := P.comm 0
    rw [dNext_eq_zero _ _ (by simp),prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      zero_add] at E
    have e : pushZ H.finish 0 x = integralD X 0 (H.pr 0 x) +
        (show ZChain X 0 from (chainMap ℤ ℤ (𝟙 (TopCat.of X))).f 0 x) := congrArg (fun f => f.hom x) E
    rw [e,hi,add_sub_cancel_left,sub_self]
    exact sup_zero
  | succ k =>
    have E := P.comm (k+1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k+1) k from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (k+2) (k+1) from rfl)] at E
    have e : pushZ H.finish (k+1) x = H.pr k (integralD X k x) +
        integralD X (k+1) (H.pr (k+1) x) +
        (show ZChain X (k+1) from (chainMap ℤ ℤ (𝟙 (TopCat.of X))).f (k+1) x) := congrArg (fun f => f.hom x) E
    rw [e,hi,sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
    exact H.pr_supported hx

lemma Motion.reflect (H : Motion C) {x : ZChain X n} (hx : relCycle C x)
    (y : ZChain X (n+1)) (hy : ∀ s ∈ (x-integralD X n y).support,
      ∀ t, H.finish (eval s t) ∈ C) : relZero C x := by
  have hp : supported C (pushZ H.finish n (x-integralD X n y)) := by
    apply supported_map
    intro s hs
    rw [show generator s = unitChain s from rfl,pushZ_unit]
    apply sup_single; exact hy s hs
  have he : pushZ H.finish n (integralD X n y) = integralD X n (pushZ H.finish (n+1) y) :=
    congrArg (fun f => f.hom y) ((chainMap ℤ ℤ (TopCat.ofHom H.finish)).comm (n+1) n).symm
  rw [map_sub,he] at hp
  refine ⟨pushZ H.finish (n+1) y-H.pr n x,?_⟩
  change supported C (x-integralD X n _)
  rw [map_sub,show x - (integralD X n (pushZ H.finish (n+1) y) - integralD X n (H.pr n x)) =
    (pushZ H.finish n x - integralD X n (pushZ H.finish (n+1) y)) -
      (pushZ H.finish n x - integralD X n (H.pr n x) - x) by abel]
  exact sup_sub hp (H.formula hx)

end Deformation

section Squeeze
variable {C : Set X}

def Motion.thenRun (H G : Motion C) : Motion C where
  run := ⟨fun p => G.run (p.1,H.run p),
    G.run.continuous.comp (continuous_fst.prodMk H.run.continuous)⟩
  init x := by simp [H.init,G.init]
  keep t x hx := G.keep t _ (H.keep t x hx)

def Localize (C : Set X) (x : X) :=
  ∀ N : Set X, IsOpen N → x ∈ N → ∃ H : Motion C, ∀ y ∉ N, H.finish y ∈ C

def Detect (C : Set X) (x : X) :=
  ∀ T : Set X, IsCompact T → x ∉ T → ∃ H : Motion C, ∀ y ∈ T, H.finish y ∈ C

lemma detect_of_localize [T2Space X] {x : X} (hl : Localize C x) : Detect C x := by
  intro T ht hx
  obtain ⟨H,hH⟩ := hl Tᶜ ht.isClosed.isOpen_compl hx
  exact ⟨H,fun y hy => hH y (fun h => h hy)⟩

lemma detect_relZero {x : X} (hd : Detect C x)
    {z : ZChain X n} (hz : relCycle C z) (hl : relZero {x}ᶜ z) : relZero C z := by
  obtain ⟨w,hw⟩ := hl
  let v := z-integralD X n w
  let T := ⋃ s ∈ v.support, range (eval s)
  have ht : IsCompact T := v.support.finite_toSet.isCompact_biUnion
    (fun s _ => isCompact_range (eval s).continuous)
  have hx : x ∉ T := by
    intro h
    obtain ⟨s,hs,t,he⟩ := mem_iUnion₂.mp h
    exact hw s hs t he
  obtain ⟨H,hH⟩ := hd T ht hx
  exact H.reflect hz w (fun s hs t => hH _ (mem_iUnion₂.mpr ⟨s,hs,t,rfl⟩))

lemma absolute_motion (H : Motion C) (hH : ∀ x, H.finish x ∈ C)
    {z : ZChain X n} (hz : relCycle C z) : relZero C z :=
  H.reflect hz 0 (fun _ _ _ => hH _)

lemma integral_local_motion (C : Set X) (P : Prop) (w : ZChain X n)
    (H : Motion C) (hH : ∀ x, H.finish x ∈ C) : integralLocal C P w :=
  ⟨fun _ _ _ => absolute_motion H hH,fun _ h => .inl (absolute_motion H hH h)⟩

lemma relCycle_le {A B : Set X} (h : A ⊆ B) {z : ZChain X n}
    (hz : relCycle A z) : relCycle B z := by
  cases n with
  | zero => trivial
  | succ n => exact fun s hs t => h (hz s hs t)

lemma relCycle_sub_mul {z w : ZChain X n} (hz : relCycle C z) (hw : relCycle C w)
    (m : ℤ) : relCycle C (z - m • w) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported C (integralD X n _)
    rw [map_sub,map_zsmul]
    exact sup_sub hz (fun s hs => hw s (Finsupp.support_smul hs))

lemma relZero_decompose {A B : Set X} (hab : A ⊆ B)
    {y z w : ZChain X n} (hw : relZero A (w-z)) (m : ℤ)
    (hy : relZero B (y-m • z)) : relZero B (y-m • w) := by
  obtain ⟨c,hc⟩ := hw
  obtain ⟨d,hd⟩ := hy
  have H : supported B (m • (w-z-integralD X n c)) :=
    fun s hs t => hab (hc s (Finsupp.support_smul hs) t)
  refine ⟨d-m • c,?_⟩
  change supported B (y-m • w-integralD X n (d-m • c))
  rw [map_sub,map_zsmul,show y-m • w-(integralD X n d-m • integralD X n c) =
    y-m • z-integralD X n d-m • (w-z-integralD X n c) by simp only [smul_sub]; abel]
  exact sup_sub hd H

lemma integral_local_detect (M : PLManifold) {C : Set M} {P : Prop} (hp : P)
    {z w : ZChain M M.dim} (hz : fundamental (bd M) z) (hc : relCycle C w)
    (hr : relZero (bd M) (w-z)) {x : M} (hx : x ∉ bd M) (hxC : x ∉ C)
    (hd : Detect C x) : integralLocal C P w := by
  have h1 : C ⊆ {x}ᶜ := fun y hy e => hxC ((show y = x from e) ▸ hy)
  have h2 : bd M ⊆ {x}ᶜ := fun y hy e => hx ((show y = x from e) ▸ hy)
  constructor
  · intro k hk y hy
    exact detect_relZero hd hy
      (relZero_of_vanish _ (interior_group M x hx k hk) y (relCycle_le h1 hy))
  intro y hy
  obtain ⟨m,hm,_⟩ := hz.2 x hx y (relCycle_le h1 hy)
  exact .inr ⟨hp,m,detect_relZero hd (relCycle_sub_mul hy hc m)
    (relZero_decompose h2 hr m hm)⟩
end Squeeze

section StarHomology

lemma isClosed_antistar (h : Triangulation K X) (F : Finset V) :
    IsClosed (antistar h F) := by
  have e : antistar h F = ⋃ v ∈ F, Set.ofPred (fun x : X => (h.symm x).val v = 0) := by
    ext x
    simp [antistar]
  rw [e]
  apply isClosed_biUnion_finset
  intro v _
  exact isClosed_eq ((continuous_apply v).comp
    (continuous_subtype_val.comp h.symm.continuous)) continuous_const

/-- The deformation in barycentric coordinates preserves the entire relative
subspace because the antistar and the prescribed subcomplex are closed under faces. -/
lemma localize_antistar [CompactSpace X] {F : Finset V} (hn : F.Nonempty)
    (hf : F ∈ K.faces) {x : X} (hx : (h.symm x).val = bary F)
    {B : Set X} (hb : faceClosed h B) : Localize (antistar h F ∪ B) x := by
  intro N ho hxN
  obtain ⟨G,h0,hkeep,h1⟩ := StarPush.localize h F hn hf x hx N ho hxN
  exact ⟨⟨G,h0,fun t y hy => antistar_closed_faces h F hb y hy _ (hkeep t y)⟩,
    fun y hy => Or.inl (h1 y hy)⟩

/-- At a boundary point, pushing off the point first lets localization
move the whole compact manifold into the antistar. -/
lemma boundary_motion (M : PLManifold) [CompactSpace M] {x : M} (hx : x ∈ bd M)
    {C : Set M} (hc : IsClosed C) (hxc : x ∉ C) (hl : Localize C x) :
    ∃ H : Motion C, ∀ z, H.finish z ∈ C := by
  have : T2Space M := M.data.hausdorff
  obtain ⟨G,h0,hfix,h1⟩ := BoundaryPush.avoid M x hx Cᶜ hc.isOpen_compl hxc
  have keep (t) (z) (hz : z ∈ C) : G (t,z) ∈ C := by
    rw [hfix t z (fun h => h hz)]
    exact hz
  let H : Motion C := ⟨G,h0,keep⟩
  have hmiss : x ∉ range H.finish := by
    rintro ⟨z,hz⟩
    exact h1 z hz
  obtain ⟨J,hJ⟩ := detect_of_localize hl _ (isCompact_range H.finish.continuous) hmiss
  exact ⟨H.thenRun J,fun z => hJ (H.finish z) (mem_range_self z)⟩

/-- When the relative subspace includes the boundary, first expand away
from an interior point of the chart, fixing the boundary. Localization
then moves the part outside the smaller neighborhood into the antistar. -/
lemma boundary_detect (M : PLManifold) [CompactSpace M] {x : M} (hx : x ∈ bd M)
    {C : Set M} (hc : IsClosed C) (hxc : x ∉ C) (hl : Localize (C ∪ bd M) x) :
    ∃ y, y ∉ bd M ∧ y ∉ C ∪ bd M ∧ Detect (C ∪ bd M) y := by
  obtain ⟨y,hy,hyb,N,ho,hxN,_,hpush⟩ := BoundaryPush.expand M x hx Cᶜ hc.isOpen_compl hxc
  obtain ⟨J,hJ⟩ := hl N ho hxN
  refine ⟨y,hyb,fun he => he.elim (fun h => hy h) hyb,?_⟩
  intro T ht hyt
  obtain ⟨G,h0,hfix,hbd,h1⟩ := hpush T ht hyt
  have keep (t) (z) (hz : z ∈ C ∪ bd M) : G (t,z) ∈ C ∪ bd M := by
    rcases hz with hz|hz
    · rw [hfix t z (fun h => h hz)]
      exact .inl hz
    rw [hbd t z hz]
    exact .inr hz
  let H : Motion (C ∪ bd M) := ⟨G,h0,keep⟩
  refine ⟨H.thenRun J,?_⟩
  intro z hz
  rcases h1 z hz with he|he
  · exact hJ _ he
  exact J.keep 1 _ (.inr he)

theorem star_homology : starHomology := by
  intro M _ V K _ h _ z hz w _ hc hr A B hAB p u hu
  have : T2Space M := M.data.hausdorff
  let F := lastFace h u
  let x := eval u (.single (Fin.last p))
  have hs := of_flag hu
  have hn : F.Nonempty := Finset.card_pos.mp (by unfold F; rw [flag_card hu]; omega)
  have hx : (h.symm x).val = bary F := last_coords hs
  have hxF : x ∉ antistar h F := by
    rintro ⟨v,hv,h0⟩
    rw [hx] at h0
    exact (bary_pos hv).ne' h0
  have hb : faceClosed h B := by
    rcases hAB with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact fun _ he => he.elim
    exact boundary_subcomplex M h
  have hl := localize_antistar hn (lastFace_mem hs) hx hb
  by_cases hxb : x ∈ bd M
  · rcases hAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [union_empty] at hl ⊢
      obtain ⟨H,hH⟩ := boundary_motion M hxb (isClosed_antistar h F) hxF hl
      exact integral_local_motion _ _ w H hH
    obtain ⟨y,hy,hyC,hd⟩ := boundary_detect M hxb (isClosed_antistar h F) hxF hl
    exact integral_local_detect M (fun hi => (hi (base p)).elim) hz
      (relCycle_le subset_union_right hc) hr hy hyC hd
  -- Every boundary point with all F-coordinates nonzero would carry x as a face.
  have hsub : bd M ⊆ antistar h F := by
    intro y hy
    by_contra he
    apply hxb
    apply boundary_subcomplex M h y hy x
    intro v hv
    rw [hx]
    exact (bary_mem hn).2.1 v (fun hF => he ⟨v,hF,hv⟩)
  have hab : A ⊆ bd M ∧ B ⊆ bd M := by
    rcases hAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Subset.rfl,empty_subset _⟩
    exact ⟨empty_subset _,Subset.rfl⟩
  have ha : ¬inside A u := fun hi => hxb (hab.1 (hi (.single (Fin.last p))))
  have hxC : x ∉ antistar h F ∪ B := fun he => he.elim hxF (fun hy => hxb (hab.2 hy))
  exact integral_local_detect M ha hz (relCycle_le (hsub.trans subset_union_left) hc)
    hr hxb hxC (detect_of_localize hl)

end StarHomology

/-- Capping with any oriented flag representative of the fundamental class
gives duality for both boundary choices and arbitrary local coefficients. -/
theorem duality : statement.{v} := duality_of_star_homology star_homology

end IndexGeometry.TOP08.FlagCap
