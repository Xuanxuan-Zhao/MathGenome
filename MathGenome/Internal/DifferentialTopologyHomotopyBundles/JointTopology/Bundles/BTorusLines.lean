import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagTower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveProducts
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct Topology Set
open ProjectiveProducts LineSpaces
open scoped unitInterval
open private JointTopology.Bundles.Grass.trivial_class from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassLimit
variable {K : Type} [RCLike K] {r : ℕ}

theorem real : realType := by
  intro μ
  obtain ⟨w,c,hw,hc⟩ := LineClass.real
  refine ⟨w,c,hw,hc,?_⟩
  apply allPowers μ w (by decide) (by decide) (eventuallyStable ℝ (ZMod 2))
  intro n
  obtain ⟨y,hy,gen⟩ := realFinite μ n
  suffices h : hPullback (ZMod 2) (stage ℝ n) 1 w = y by rwa [h]
  apply ProjectiveRing.real_detection n _ y _ gen
  intro hn h
  have he := (oneRange ℝ (ZMod 2) n 1 (by simp [hn])).1 (h.trans (map_zero _).symm)
  exact hw (he ▸ map_zero _)

/-- The evaluation that detects the normalized classifier need not be
definitionally the evaluation chosen in the restriction isomorphism.
Writing the classifier as a multiple of a basis vector and evaluating it
shows that its coefficient divides −1. -/
theorem complex : complexType := by
  refine ⟨?_,ProjectiveProducts.complex⟩
  intro μ
  obtain ⟨w,c,⟨g,hg,ev⟩,hc⟩ := LineClass.complex
  refine ⟨w,c,⟨g,hg,ev⟩,hc,?_⟩
  obtain ⟨bj,t,_,bt,_⟩ := complexRestriction
  let e : LineClass.H ℤ 2 (LineSpaces.Infinite ℂ) →ₗ[ℤ] ℤ :=
    (LinearMap.applyₗ (R := ℤ) t).comp (eval.comp (res ℂ ℤ 2))
  have be : Function.Bijective e := bt.comp bj
  obtain ⟨b,hb⟩ := be.2 1
  have he (x) : e x • b = x := be.1 (by rw [map_zsmul,hb,zsmul_eq_mul,Int.cast_id,mul_one])
  let l : LineClass.H ℤ 2 (LineSpaces.Infinite ℂ) →ₗ[ℤ] ℤ :=
    (LinearMap.applyₗ (R := ℤ) g).comp (eval.comp (res ℂ ℤ 2))
  have unit : IsUnit (e w) := by
    have hh := congrArg l (he w)
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,show l w = -1 from ev] at hh
    exact isUnit_of_dvd_one ⟨-l b,by rw [mul_neg,hh,neg_neg]⟩
  apply allPowers μ w (by decide) (by norm_num) (eventuallyStable ℂ ℤ)
  intro n
  obtain ⟨y,_,hy,_⟩ := complexFinite ℤ μ n
  apply replaceGenerator μ y (by decide) hy
  intro hn z
  have h : 2+1 < Module.finrank ℝ ℂ * (n+1) := by rw [Complex.finrank_real_complex]; omega
  obtain ⟨a,rfl⟩ := (oneRange ℂ ℤ n 2 (by omega)).2 h z
  obtain ⟨k,hk⟩ := (show e w ∣ e a from unit.dvd)
  have eq : k • w = a := be.1 (by rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm,← hk])
  refine ⟨Int.cast (R := ℤ) k,?_⟩
  dsimp only
  rw [Int.cast_smul_eq_zsmul,← map_zsmul]
  exact congrArg (hPullback ℤ (stage ℂ n) 2) eq

/-- Contract compact subsets factor by factor in the ordinary product topology. -/
lemma compactContraction {S : Set (Total K r)} (hs : IsCompact S) :
    ∃ (u : Total K r) (H : C(I × S,Total K r)),
      (∀ a : S, H (0,a) = a.val) ∧ (∀ a : S, H (1,a) = u) := by
  choose u H h0 h1 using fun i : Fin r =>
    Grass.contractCompactFrames (hs.image (continuous_apply i))
  let j (i : Fin r) (a : S) : (fun p : Total K r => p i) '' S :=
    ⟨a.val i,a.val,a.property,rfl⟩
  have cj (i : Fin r) : Continuous (j i) :=
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  exact ⟨u,⟨fun z i => H i (z.1,j i z.2),continuous_pi fun i =>
    (H i).continuous.comp (continuous_fst.prodMk ((cj i).comp continuous_snd))⟩,
    fun a => funext fun i => h0 i (j i a), fun a => funext fun i => h1 i (j i a)⟩

lemma weakTotal (K : Type) [RCLike K] (r : ℕ) : BFibration.weak (Total K r) := by
  have : PathConnectedSpace (E K 1) := (Grass.weakStiefel K 1).1
  refine ⟨inferInstance,fun n x => ?_⟩
  have h (v : P202Specs.Topology.HigherPi (n+1) _ x) : v = 1 := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective v
    exact JointTopology.Bundles.Grass.trivial_class compactContraction a
  exact ⟨fun v w => (h v).trans (h w).symm⟩

section Covers
variable {X : Type} [TopologicalSpace X]

lemma simultaneous {ι : Type} [Finite ι] (A : ι → Set X → Prop)
    (h : ∀ i, NumerableBy (A i)) :
    NumerableBy (fun U => ∀ i, ∃ V, A i V ∧ U ⊆ V) := by
  classical
  suffices ∀ s : Finset ι, NumerableBy (fun U => ∀ i ∈ s, ∃ V, A i V ∧ U ⊆ V) by
    let ft : Fintype ι := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hc : NumerableCover (fun _ : Unit => (univ : Set Unit)) :=
      paracompactNumerable _ (fun _ => isOpen_univ) (fun _ => ⟨(),mem_univ _⟩)
    exact ⟨Unit,_,pullNumerable hc (fun _ : X => ()) continuous_const,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨J,U,⟨ou,cu,ρ,hρ⟩,hu⟩ := ih
    obtain ⟨L,V,⟨ov,cv,τ₂,hτ₂⟩,hv⟩ := h i
    obtain ⟨τ,hτ,_⟩ := interPartition ρ τ₂ hρ hτ₂
    refine ⟨J × L,fun p => U p.1 ∩ V p.2,
      ⟨fun p => (ou _).inter (ov _),?_,τ,hτ⟩,?_⟩
    · intro x
      obtain ⟨j,hj⟩ := cu x
      obtain ⟨l,hl⟩ := cv x
      exact ⟨(j,l),hj,hl⟩
    intro p k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_,hv _,inter_subset_right⟩
    obtain ⟨W,hw,hs⟩ := hu p.1 k hk
    exact ⟨W,hw,inter_subset_left.trans hs⟩
end Covers

section Construction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))

/-- Equivariant maps into the individual frame spaces supply coordinates
for a principal torus chart on a common refinement. -/
lemma fromCoordinates (hp : NumerablePrincipal P) (π : Y → X)
    (A : RightAction (T K r) Y) (q : IsQuotientMap π)
    (act : Continuous (fun z : Y × T K r => A.act z.1 z.2))
    (inv : ∀ y g, π (A.act y g) = π y)
    (orbit : ∀ y z, π y = π z → ∃ g, A.act y g = z)
    (f : C(X,Base K r)) (a : C(Y,Total K r))
    (base : ∀ y i, P.proj (a y i) = f (π y) i)
    (eqv : ∀ y g i, a (A.act y g) i = P.action.act (a y i) (g i)) :
    ∃ D : PrincipalBundle (T K r) X Y,
      D.proj = π ∧ D.action.act = A.act ∧ NumerablePrincipal D ∧ Factors P D f := by
  classical
  have := P.group_topology
  let R (i : Fin r) (V : Set X) := ∃ c : PrincipalChart P.proj P.action,
    V = (fun x => f x i) ⁻¹' c.baseSet
  have num (i) : NumerableBy (R i) := by
    obtain ⟨J,U,h,hc⟩ := hp
    refine ⟨J,_,pullNumerable h _ ((continuous_apply i).comp f.continuous),?_⟩
    intro j
    obtain ⟨c,e⟩ := hc j
    exact ⟨c,by rw [e]; rfl⟩
  obtain ⟨J,U,h,hc⟩ := simultaneous R num
  have charts (j : J) : ∃ c : PrincipalChart π A, c.baseSet = U j ∧
      ∀ _ : c.baseSet, True := by
    have ch (i : Fin r) : ∃ c : PrincipalChart P.proj P.action,
        ∀ y, π y ∈ U j → P.proj (a y i) ∈ c.baseSet := by
      obtain ⟨V,⟨c,rfl⟩,s⟩ := hc j i
      exact ⟨c,fun y hy => by rw [base]; exact s hy⟩
    choose c hmem using ch
    let u (y : Y) (i : Fin r) := if h : P.proj (a y i) ∈ (c i).baseSet then
      ((c i).trivialization ⟨a y i,h⟩).2⁻¹ else 1
    refine Grass.Charts.makeChart A q act inv orbit _ (h.1 j) u ?_ ?_ (fun _ => True)
      (fun _ _ => True.intro)
    · apply continuous_pi
      intro i
      let b (y : π ⁻¹' U j) : P.proj ⁻¹' (c i).baseSet :=
        ⟨a y.val i,hmem i _ y.property⟩
      have cb : Continuous b :=
        ((continuous_apply i).comp (a.continuous.comp continuous_subtype_val)).subtype_mk _
      apply ((c i).trivialization.continuous.comp cb).snd.inv.congr
      intro y
      simp only [u, dite_eq_left (hmem i y.val y.property)]
      rfl
    · intro y hy g
      funext i
      have hm := hmem i (A.act y g) (by rwa [inv])
      rw [eqv] at hm
      change g i * u (A.act y g) i = u y i
      simp only [u, eqv, dite_eq_left hm, dite_eq_left (hmem i y hy)]
      rw [(c i).equivariant ⟨a y i,hmem i y hy⟩ (g i) hm, mul_inv_rev, mul_inv_cancel_left]
  obtain ⟨D,p,d,n,_⟩ := Grass.Charts.assemble π A inferInstance q act inv U h
    (fun _ _ => True) charts
  refine ⟨D,p,d,n,?_⟩
  intro i
  obtain ⟨W⟩ := Change.extension D (character K i) (continuous_apply i)
  obtain ⟨e,_⟩ := Change.identify D _ W P
    ⟨_,(continuous_apply i).comp f.continuous⟩ ⟨_,(continuous_apply i).comp a.continuous⟩
    (fun y => by rw [p]; exact base y i) (fun y g => by rw [d]; exact eqv y g i)
  exact ⟨W,⟨e⟩⟩
end Construction

lemma openSpan (K : Type) [RCLike K] :
    IsOpenQuotientMap (Grass.spanMap : E K 1 → B K 1) := by
  obtain ⟨P,hp,ha,_,_⟩ := (Grass.Charts.principal K 1 le_rfl).2
  have q := (Grass.Charts.quotient K 1 le_rfl).2
  rw [← hp] at q ⊢
  refine ⟨q.surjective,q.continuous,?_⟩
  intro S hs
  rw [← q.isOpen_preimage]
  have eq : P.proj ⁻¹' (P.proj '' S) =
      ⋃ g, (fun p => P.action.act p g) ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨g,hg,_⟩ := API.uniqueAction P p z h.symm
      exact mem_iUnion.mpr ⟨g,show P.action.act p g ∈ S by rwa [hg]⟩
    · intro h
      obtain ⟨g,hg⟩ := mem_iUnion.mp h
      exact ⟨_,hg,P.proj_act p g⟩
  rw [eq]
  exact isOpen_iUnion fun _ => hs.preimage
    (P.continuous_action.comp (continuous_id.prodMk continuous_const))

lemma standardExists (K : Type) [RCLike K] (r : ℕ) (hr : 1 ≤ r) :
    ∃ U : PrincipalBundle (isometryGroup K r) (B K r) (E K r), Standard U := by
  exact Grass.Models.models.{0}.2.2.2.2.2.2.1 K r hr

lemma power (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (hp : Standard P) (r : ℕ) :
    ∃ Q : PrincipalBundle (T K r) (Base K r) (Total K r), ProductModel P Q := by
  let A : RightAction (T K r) (Total K r) :=
    ⟨fun p g i => P.action.act (p i) (g i),fun p => funext fun _ => P.action.act_one _,
      fun p g h => funext fun _ => P.action.act_mul _ _ _⟩
  let π : Total K r → Base K r := fun p i => P.proj (p i)
  have q : IsQuotientMap π := by
    have h : IsOpenQuotientMap P.proj := hp.1.symm ▸ openSpan K
    exact (IsOpenQuotientMap.piMap (f := fun _ : Fin r => P.proj) (fun _ => h)).isQuotientMap
  have act : Continuous fun z : Total K r × T K r => A.act z.1 z.2 :=
    continuous_pi fun i => P.continuous_action.comp (f := fun z : Total K r × T K r => (z.1 i,z.2 i))
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))
  have orbit (p z : Total K r) (e : π p = π z) : ∃ g, A.act p g = z := by
    choose g h using fun i => (API.uniqueAction P (p i) (z i) (congrFun e i)).exists
    exact ⟨g,funext h⟩
  obtain ⟨Q,p,d,n,F⟩ := fromCoordinates P hp.2.2.1 π A q act
    (fun _ _ => funext fun _ => P.proj_act _ _) orbit
    (ContinuousMap.id _) (ContinuousMap.id _) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have := (Grass.Charts.planesT2 K 1 le_rfl).2
  have := (Grass.Charts.matrix_embedding (K := K) (r := 1)).t2Space
  exact ⟨Q,p,d,n,weakTotal K r,Grass.Models.universal_of_weak Q n (weakTotal K r),F⟩

theorem product : productType := by
  intro K _ r
  obtain ⟨P,hp⟩ := standardExists K 1 le_rfl
  obtain ⟨Q,hq⟩ := power P hp r
  exact ⟨P,Q,hp,hq⟩

section Columns
open Grass
def slot (i : Fin r) : Std K 1 →ₗ[K] Std K r where
  toFun x := Pi.single i (x 0)
  map_add' x y := by ext j; simp [Pi.single_apply]; split <;> simp
  map_smul' c x := by ext j; simp [Pi.single_apply]

lemma slot_pair (i : Fin r) (v w : Std K 1) :
    pairing (slot i v) (slot i w) = pairing v w := by
  simp [pairing,slot,Pi.single_apply]

def column {s : WithTop ℕ} (p : Stiefel K r s) (i : Fin r) : Stiefel K 1 s where
  eval := p.eval.comp (slot i)
  inj := p.inj.comp (by
    intro v w h
    ext j
    rw [Subsingleton.elim j 0]
    simpa [slot] using congrFun h i)
  orth := by
    obtain ⟨N,h,z,b⟩ := p.orth
    exact ⟨N,h,fun v => z _, fun v w => (b _ _).trans (slot_pair i v w)⟩

lemma column_one {s : WithTop ℕ} (p : Stiefel K r s) (i : Fin r) :
    columns (column p i) 0 = columns p i := by
  change p.eval (Pi.single i ((Pi.single (0 : Fin 1) 1 : Std K 1) 0)) = _
  rw [Pi.single_eq_same]; rfl

lemma column_cont (i : Fin r) : Continuous (fun p : E K r => column p i) := by
  apply continuous_iSup_dom.mpr
  intro N
  apply continuous_coinduced_dom.mpr
  have h : Continuous (fun p : Stiefel K r ↑N => column p i) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    rw [Subsingleton.elim j 0]
    simp only [Function.comp_def,column_one]
    exact (continuous_apply i).comp
      (continuous_induced_dom (f := (columns : Stiefel K r ↑N → _)))
  apply continuous_iSup_rng (i := N)
  rw [continuous_iff_coinduced_le]
  exact coinduced_mono (f := Grass.extend (𝕜 := K) (r := 1) (s := ↑N) (t := ⊤) le_top) (continuous_iff_coinduced_le.mp h)

def scalar (g : isometryGroup K 1) : K := g.val (fun _ => 1) 0

lemma scalar_eval (g : isometryGroup K 1) (x : Std K 1) :
    g.val x 0 = scalar g * x 0 := by
  have e : x = x 0 • (fun _ => 1 : Std K 1) := by ext i; fin_cases i; simp
  conv => lhs; rw [e,map_smul]
  exact mul_comm _ _

lemma scalar_mul (g h : isometryGroup K 1) : scalar (g*h) = scalar g * scalar h :=
  scalar_eval g (h.val (fun _ => 1))

lemma scalar_norm (g : isometryGroup K 1) : star (scalar g) * scalar g = 1 := by
  simpa [scalar,pairing] using g.property (fun _ => 1) (fun _ => 1)

def diagonal (g : T K r) : isometryGroup K r :=
  ⟨{ toFun := fun x i => scalar (g i) * x i
     invFun := fun x i => star (scalar (g i)) * x i
     left_inv := by intro x; ext i; simp only [← mul_assoc, scalar_norm,one_mul]
     right_inv := by intro x; ext i; simp only [← mul_assoc,mul_comm (scalar _) (star _),scalar_norm,one_mul]
     map_add' := by intro x y; ext i; simp [mul_add]
     map_smul' := by intro c x; ext i; simp [mul_left_comm] },by
    intro v w
    apply Finset.sum_congr rfl
    intro i _
    change star (scalar (g i) * v i) * (scalar (g i) * w i) = _
    rw [star_mul,mul_assoc,← mul_assoc (star (scalar (g i))),scalar_norm,one_mul]⟩

lemma diag_single (g : T K r) (i : Fin r) (t : K) :
    (diagonal g).val (Pi.single i t) = Pi.single i (scalar (g i) * t) := by
  ext j
  by_cases h : j = i
  · subst j; simp [diagonal]
  · simp [diagonal,h]

lemma column_act (p : E K r) (g : T K r) (i : Fin r) :
    column (Grass.right p (diagonal g)) i = Grass.right (column p i) (g i) := by
  apply Charts.columns_injective
  ext j : 1
  rw [Subsingleton.elim j 0]
  rw [column_one]
  change p.eval ((diagonal g).val (Pi.single i 1)) =
    p.eval (Pi.single i ((g i).val (Pi.single 0 1) 0))
  rw [diag_single,scalar_eval,Pi.single_eq_same]
end Columns

def diagHom (K : Type) [RCLike K] (r : ℕ) :
    ContinuousMonoidHom (T K r) (isometryGroup K r) where
  toFun := diagonal
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext i
    exact one_mul _
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext i
    change scalar (g i * h i) * v i = scalar (g i) * (scalar (h i) * v i)
    rw [scalar_mul,mul_assoc]
  continuous_toFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply gl_cont
    intro v
    apply continuous_pi
    intro i
    have c : Continuous fun g : T K r => (g i).val :=
      continuous_subtype_val.comp (continuous_apply i)
    have h : Continuous fun g : T K r => scalar (g i) :=
      (continuous_apply (0 : Fin 1)).comp
        (gl_eval c (continuous_const (y := (fun _ => 1 : Std K 1))))
    exact h.mul continuous_const

lemma diagonal_injective : Function.Injective (diagHom K r) := by
  intro g h e
  funext i
  have s : scalar (g i) = scalar (h i) := by
    have a := congrArg (fun q : isometryGroup K r => q.val (fun _ => 1) i) e
    change scalar (g i) * 1 = scalar (h i) * 1 at a
    simpa using a
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  funext j
  rw [Subsingleton.elim j 0,scalar_eval,scalar_eval,s]

lemma scalar_nonzero (g : isometryGroup K 1) : scalar g ≠ 0 :=
  right_ne_zero_of_mul ((scalar_norm g).symm ▸ one_ne_zero)

open FrameEquivalence
section Decomposition
open FlagTower
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {V : JointTopology.VBundle K X} {m : V.Metric}
  {U : PrincipalBundle (isometryGroup K V.rank) X Y}
  (L : Link (isometryGroup K V.rank).subtype U V (some m))

abbrev Decomp (m : V.Metric) := Stage m (ContinuousMap.id X) V.rank
def unit (K : Type) [RCLike K] {r : ℕ} (i : Fin r) : Std K r := Pi.single i 1

lemma unit_pair (i j : Fin r) :
    pairing (unit K i) (unit K j) = if i = j then 1 else 0 := by
  simp [pairing,unit,Pi.single_apply,eq_comm]

def line {x : X} (a : Std K V.rank ≃ₗ[K] V.E x) (i : Fin V.rank) :
    Frames.Line K (V.E x) :=
  ⟨Submodule.span K {a (unit K i)},finrank_span_singleton
    (a.map_ne_zero_iff.mpr (by
      intro h
      have e := congrFun h i
      simp [unit] at e))⟩

def decompose {x : X} (a : Std K V.rank ≃ₗ[K] V.E x)
    (h : ∀ v w, m.inner x (a v) (a w) = pairing v w) : Decomp m where
  base := x
  lines := line a
  allowed := by
    intro i
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    intro w hw
    apply FlagTower.swap m
    let l : V.E x →ₗ[K] K :=
      { toFun := m.inner x (a (unit K i))
        map_add' := m.add _ _
        map_smul' := m.smul _ _ }
    have sub : initial (line a) i.val ≤ LinearMap.ker l := by
      refine iSup_le fun j => iSup_le fun hj => Submodule.span_le.mpr ?_
      rintro _ (rfl : _ = _)
      change m.inner x (a (unit K i)) (a (unit K j)) = 0
      rw [h,unit_pair,ite_eq_right (ne_of_gt (show j < i from hj))]
    exact sub hw

def basisAt (p : Y) := (L.linear _ p rfl).choose

lemma ev_basis (p : Y) (v) : L.ev p v = ⟨U.proj p,basisAt L p v⟩ :=
  (L.linear _ p rfl).choose_spec.1 v

lemma iso_basis (p : Y) (v w) :
    m.inner (U.proj p) (basisAt L p v) (basisAt L p w) = pairing v w :=
  (L.linear _ p rfl).choose_spec.2 v w

def project (p : Y) : Decomp m := decompose (basisAt L p) (iso_basis L p)

lemma project_cont : Continuous (project L) := by
  apply continuous_induced_rng.mpr
  refine U.continuous_proj.prodMk (continuous_pi fun i => ?_)
  apply chart_in V Projective.base (lineCoordinates V)
    (fun p => ⟨U.proj p,line (basisAt L p) i⟩) U.continuous_proj
  intro e he
  let Z := {p : Y // U.proj p ∈ e.baseSet}
  let g (z : Z) := (basisAt L z.val).trans (coordinates V e _ z.property)
  have cg : Continuous g := by
    apply gl_cont
    intro v
    apply to_std V e (x := fun z : Z => U.proj z.val) (fun z => z.property)
      (v := fun z => basisAt L z.val v)
    exact (L.cont.comp (continuous_subtype_val.prodMk continuous_const)).congr
      (fun z => ev_basis L z.val v)
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (subspace_action.comp
    (cg.prodMk (continuous_const (y := Submodule.span K {unit K i})))).congr
  intro z
  change (Submodule.span K {unit K i}).map (g z).toLinearMap =
    (Submodule.span K {basisAt L z.val (unit K i)}).map
      (coordinates V e _ z.property).toLinearMap
  rw [Submodule.map_span,Submodule.map_span,image_singleton,image_singleton]
  rfl

lemma project_formula (p : Y) {x : X} (a : Std K V.rank ≃ₗ[K] V.E x)
    (e : ∀ v, L.ev p v = ⟨x,a v⟩)
    (h : ∀ v w, m.inner x (a v) (a w) = pairing v w) :
    project L p = decompose a h := by
  have hx := (L.base p 0).symm.trans (congrArg Bundle.TotalSpace.proj (e 0))
  change U.proj p = x at hx
  subst x
  have eq : basisAt L p = a := LinearEquiv.ext fun v =>
    Bundle.TotalSpace.mk_inj.mp ((ev_basis L p v).symm.trans (e v))
  subst a
  rfl

lemma project_act (p : Y) (g : T K V.rank) :
    project L (U.action.act p (diagonal g)) = project L p := by
  let a := (diagonal g).val.trans (basisAt L p)
  have h (v w) : m.inner (U.proj p) (a v) (a w) = pairing v w :=
    (iso_basis L p _ _).trans ((diagonal g).property v w)
  rw [project_formula L _ a (fun v => (L.act p (diagonal g) v).trans (ev_basis L p _)) h]
  refine same_stage m (decompose a h) (project L p) rfl ?_
  intro i
  apply congrArg (Projective.mk (V := V) (U.proj p))
  apply Subtype.ext
  change Submodule.span K {basisAt L p ((diagonal g).val (Pi.single i 1))} =
    Submodule.span K {basisAt L p (Pi.single i 1)}
  rw [diag_single,← smul_eq_mul, Pi.single_smul',map_smul,Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (scalar_nonzero _))]

lemma phase (c : K) (hc : star c * c = 1) : ∃ g : isometryGroup K 1, scalar g = c := by
  let u : Kˣ := ⟨c,star c,(mul_comm _ _).trans hc,hc⟩
  have h (v w : Std K 1) : pairing (c • v) (c • w) = pairing v w := by
    apply Finset.sum_congr rfl
    intro i _
    change star (c * v i) * (c * w i) = _
    rw [star_mul,mul_assoc,← mul_assoc (star c),hc,one_mul]
  exact ⟨⟨LinearEquiv.smulOfUnit u,h⟩,mul_one c⟩

lemma project_orbit (p q : Y) (e : project L p = project L q) :
    ∃ g : T K V.rank, U.action.act p (diagonal g) = q := by
  have eq : U.proj p = U.proj q := congrArg Stage.base e
  obtain ⟨a,ea,ha⟩ := L.linear _ p eq
  change ∀ v w, m.inner _ (a v) (a w) = pairing v w at ha
  rw [project_formula L p a ea ha] at e
  have he : line a = line (basisAt L q) := by
    unfold project decompose at e
    exact eq_of_heq (Stage.mk.inj e).2
  have step (i : Fin V.rank) :
      ∃ g : isometryGroup K 1, scalar g • a (unit K i) = basisAt L q (unit K i) := by
    have mem : basisAt L q (unit K i) ∈ (line a i).val := by
      rw [he]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have h : star c * c = 1 := by
      have hh := iso_basis L q (unit K i) (unit K i)
      rw [← hc,← m.symm,m.smul,← m.symm,m.smul,ha,unit_pair,ite_eq_left rfl,
        mul_one,star_mul,star_star,mul_comm] at hh
      exact hh
    obtain ⟨g,hg⟩ := phase c h
    exact ⟨g,by rwa [hg]⟩
  choose g hg using step
  refine ⟨g,L.separates (orthoModel K _) ?_⟩
  have h : (diagonal g).val.trans a = basisAt L q := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun K (Fin V.rank)).ext
    intro i
    rw [Pi.basisFun_apply]
    change a ((diagonal g).val (Pi.single i 1)) = _
    rw [diag_single,← smul_eq_mul, Pi.single_smul',map_smul]
    exact hg i
  intro v
  rw [L.act,ea,ev_basis,← h]
  rfl

lemma adapted (d : Decomp m) (w : Fin V.rank → V.E d.base)
    (hw : ∀ i, w i ∈ (d.lines i).val)
    (hn : ∀ i, lengthScalar V m d.base (w i) ≠ 0) :
    ∃ a : Std K V.rank ≃ₗ[K] V.E d.base,
      (∀ v t, m.inner d.base (a v) (a t) = pairing v t) ∧
      ∀ i, a (unit K i) = (lengthScalar V m d.base (w i))⁻¹ • w i := by
  let : InnerProductSpace.Core K (V.E d.base) := metricCore V m d.base
  let : NormedAddCommGroup (V.E d.base) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := K)
  let : InnerProductSpace K (V.E d.base) := InnerProductSpace.ofCore (metricCore V m d.base).toCore
  let v := fun i => (lengthScalar V m d.base (w i))⁻¹ • w i
  have mem (i) : v i ∈ (d.lines i).val := (d.lines i).val.smul_mem _ (hw i)
  have orth (i j) (h : i < j) : m.inner d.base (v i) (v j) = 0 :=
    d.allowed j (mem j) _ ((le_iSup₂_of_le i (show i.val < j.val from h)
      (le_refl (d.lines i).val) : (d.lines i).val ≤ initial d.lines j.val) (mem i))
  have ho : Orthonormal K v := by
    rw [orthonormal_iff_ite]
    intro i j
    split
    · subst j
      have nz : (‖w i‖ : K) ≠ 0 := hn i
      have nz' := RCLike.ofReal_ne_zero.mp nz
      have len : ‖v i‖ = 1 := by
        change ‖(‖w i‖ : K)⁻¹ • w i‖ = 1
        rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ nz']
      rw [inner_self_eq_norm_sq_to_K,len]; simp
    · rename_i ne
      exact (lt_or_gt_of_ne ne).elim (orth i j) (fun h => FlagTower.swap m (orth j i h))
  have hdim : Fintype.card (Fin V.rank) = Module.finrank K (V.E d.base) := by
    rw [Fintype.card_fin]
    exact (VectorBundle.continuousLinearEquivAt K V.F V.E d.base).toLinearEquiv.finrank_eq.symm
  let o := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hdim).ge
  let a := (PiLp.continuousLinearEquiv 2 K (fun _ : Fin V.rank => K)).symm.toLinearEquiv
  refine ⟨a.trans o.repr.symm.toLinearEquiv,?_,?_⟩
  · intro u t
    change inner K (o.repr.symm (a u)) (o.repr.symm (a t)) = _
    rw [o.repr.symm.inner_map_map,EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro i
    change o.repr.symm (EuclideanSpace.single i 1) = v i
    rw [o.repr_symm_single]
    exact congrFun (OrthonormalBasis.coe_mk _ _) i

lemma realize (d : Decomp m) (w : Fin V.rank → V.E d.base)
    (hw : ∀ i, w i ∈ (d.lines i).val)
    (hn : ∀ i, lengthScalar V m d.base (w i) ≠ 0) :
    ∃ p : Y, project L p = d ∧
      ∀ v, L.ev p v = ⟨d.base,∑ i, v i • ((lengthScalar V m d.base (w i))⁻¹ • w i)⟩ := by
  obtain ⟨a,h,ha⟩ := adapted d w hw hn
  obtain ⟨q,hq⟩ := point U d.base
  obtain ⟨b,eb,hb⟩ := L.linear _ q hq
  change ∀ v t, m.inner _ (b v) (b t) = pairing v t at hb
  let g : isometryGroup K V.rank := ⟨a.trans b.symm,fun v t => by
    change pairing (b.symm (a v)) (b.symm (a t)) = _
    rw [← hb,b.apply_symm_apply,b.apply_symm_apply,h]⟩
  have e (v) : L.ev (U.action.act q g) v = ⟨d.base,a v⟩ := by
    rw [L.act,eb]
    exact Bundle.TotalSpace.mk_inj.mpr (b.apply_symm_apply _)
  refine ⟨U.action.act q g,?_,?_⟩
  · rw [project_formula L _ a e h]
    refine same_stage m (decompose a h) d rfl ?_
    intro i
    apply congrArg (Projective.mk (V := V) d.base)
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((line a i).property.trans (d.lines i).property.symm)
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    erw [ha]
    exact (d.lines i).val.smul_mem _ (hw i)
  · intro v
    rw [e]
    apply Bundle.TotalSpace.mk_inj.mpr
    have ex : v = ∑ i, v i • unit K i := by ext i; simp [unit,Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [ex,map_sum]
    simp_rw [map_smul,ha]

open Bundle
/-- Project fixed chart vectors onto the successive lines. Where all projections
remain nonzero, normalizing them gives a continuous local lift of the flag.
These lifts detect open sets in the base. -/
lemma project_quotient : IsQuotientMap (project L) := by
  have lift (d : Decomp m) : ∃ (Z : Type) (_ : TopologicalSpace Z)
      (b : Z → Decomp m) (s : Z → Y), IsOpenMap b ∧ d ∈ range b ∧
        Continuous s ∧ ∀ z, project L (s z) = b z := by
    let e := trivializationAt V.F V.E d.base
    let p : Decomp m → X := Stage.base
    have cp : Continuous p := (stageCoords m).fst
    let O := p ⁻¹' e.baseSet
    have op : IsOpen O := e.open_baseSet.preimage cp
    let z : O := ⟨d,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
    let c (y : O) := coordinates V e (p y.val) y.property
    have nonzero (i : Fin V.rank) : ∃ v ∈ (d.lines i).val, v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro h
      have hd := (d.lines i).property
      rw [h,finrank_bot] at hd
      contradiction
    choose v hv hn using nonzero
    let w (i : Fin V.rank) (y : O) :=
      FlagTower.proj m (y.val.lines i).val ((c y).symm (c z (v i)))
    have cw (i) : Continuous fun y : O => (⟨p y.val,w i y⟩ : V.Total) := by
      apply proj_section m cp (lineGood m i) Subtype.val continuous_subtype_val
        (fun y : O => (c y).symm (c z (v i)))
      exact from_std V e (cp.comp continuous_subtype_val) (fun y : O => y.property) continuous_const
    let len (i) (y : O) := lengthScalar V m (p y.val) (w i y)
    have cl (i) : Continuous (len i) := length_cont V m (cw i)
    let W := ⋂ i, {y : O | len i y ≠ 0}
    have ow : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_ne_fun (cl i) continuous_const
    have hz : z ∈ W := by
      apply mem_iInter.mpr
      intro i
      have eq : w i z = v i := by
        unfold w
        rw [LinearEquiv.symm_apply_apply]
        exact fixP m _ (hv i)
      change lengthScalar V m d.base (w i z) ≠ 0
      rw [eq]
      exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.pos _ _ (hn i))).ne'
    let b : W → Decomp m := fun y => y.val.val
    have cb : Continuous b := continuous_subtype_val.comp continuous_subtype_val
    have nz (y : W) (i) : len i y.val ≠ 0 := mem_iInter.mp y.property i
    choose s hs ev using fun y : W => realize L (b y) (fun i => w i y.val)
      (fun i => (parts m _ _).1) (nz y)
    refine ⟨W,inferInstance,b,s,op.isOpenMap_subtype_val.comp ow.isOpenMap_subtype_val,
      ⟨⟨z,hz⟩,rfl⟩,?_,hs⟩
    apply L.detect (orthoModel K _)
    · exact (cp.comp cb).congr fun y => (congrArg p (hs y)).symm
    intro u
    let t (y : W) := ∑ i, u i • ((len i y.val)⁻¹ • w i y.val)
    have ht : Continuous fun y : W => c y.val (t y) := by
      simp only [t,map_sum,map_smul]
      apply continuous_finsetSum
      intro i _
      have hj : Continuous fun y : O => c y (w i y) :=
        to_std V e (x := fun y : O => p y.val) (fun y => y.property) (cw i)
      exact (continuous_const (y := u i)).smul (((cl i).comp continuous_subtype_val).inv₀
        (fun y : W => nz y i) |>.smul (hj.comp continuous_subtype_val))
    have ct := from_std V e (x := fun y : W => p (b y)) (cp.comp cb)
      (fun y => y.val.property) ht
    apply ct.congr
    intro y
    change (⟨p (b y),(c y.val).symm (c y.val (t y))⟩ : V.Total) = _
    rw [LinearEquiv.symm_apply_apply]
    exact (ev y u).symm
  constructor
  · apply isCoinducing_iff.mpr
    intro S
    refine ⟨fun h => isOpen_iff_mem_nhds.mpr ?_,fun h => h.preimage (project_cont L)⟩
    intro d hd
    obtain ⟨Z,t,b,s,o,⟨z,rfl⟩,cs,hs⟩ := lift d
    have eq : b ⁻¹' S = s ⁻¹' (project L ⁻¹' S) := by ext y; simp [hs]
    exact Filter.mem_of_superset
      ((o _ (show IsOpen (b ⁻¹' S) by rw [eq]; exact h.preimage cs)).mem_nhds
        (show b z ∈ b '' (b ⁻¹' S) from ⟨z,hd,rfl⟩)) (image_preimage_subset _ _)
  · intro d
    obtain ⟨Z,t,b,s,o,⟨z,rfl⟩,cs,hs⟩ := lift d
    exact ⟨s z,hs z⟩

def toFlag (p : Y) : Flag V := (original m).symm (project L p)

lemma toFlag_line (p : Y) (i : Fin V.rank) :
    (toFlag L p).flag.spaces i.succ ⊓
      perp m _ ((toFlag L p).flag.spaces i.castSucc) =
      Submodule.span K {basisAt L p (unit K i)} := by
  have e := (original m).apply_symm_apply (project L p)
  change Stage.mk (U.proj p) (sequence m (backward m (project L p))) _ =
    Stage.mk (U.proj p) (line (basisAt L p)) _ at e
  exact congrArg Subtype.val (congrFun (eq_of_heq (Stage.mk.inj e).2) i)
end Decomposition

section Projection
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {V : JointTopology.VBundle K X} {m : V.Metric}
  {U : PrincipalBundle (isometryGroup K r) X Y}

lemma flagMap (L : Link (isometryGroup K r).subtype U V (some m)) :
    ∃ π : Y → Flag V, IsQuotientMap π ∧
    (∀ p g, π (U.action.act p (diagonal g)) = π p) ∧
    (∀ p q, π p = π q → ∃ g, U.action.act p (diagonal g) = q) ∧
    ∀ p, (π p).base = U.proj p ∧
    ∃ a : Std K r ≃ₗ[K] V.E (π p).base,
      (∀ v, L.ev p v = ⟨(π p).base,a v⟩) ∧
      ∀ i : Fin r, let j := Fin.cast L.rank.symm i
                   (π p).flag.spaces j.succ ⊓
                     FlagTower.perp m _ ((π p).flag.spaces j.castSucc) =
                     Submodule.span K {a (Pi.single i 1)} := by
  have hr := L.rank
  subst r
  refine ⟨toFlag L,(FlagTower.original m).symm.isQuotientMap.comp (project_quotient L),
    fun p g => congrArg (FlagTower.original m).symm (project_act L p g),?_,?_⟩
  · intro p q h
    exact project_orbit L p q ((FlagTower.original m).symm.injective h)
  · exact fun p => ⟨rfl,basisAt L p,ev_basis L p,toFlag_line L p⟩

def action (U : PrincipalBundle (isometryGroup K r) X Y) : RightAction (T K r) Y where
  act p g := U.action.act p (diagHom K r g)
  act_one p := by rw [map_one,U.action.act_one]
  act_mul p g h := by rw [map_mul,U.action.act_mul]

lemma action_cont (U : PrincipalBundle (isometryGroup K r) X Y) :
    Continuous (fun z : Y × T K r => (action U).act z.1 z.2) :=
  U.continuous_action.comp (continuous_fst.prodMk ((diagHom K r).continuous.comp continuous_snd))

lemma descend {Z : Type} [TopologicalSpace Z] (π : Y → X) (hπ : IsQuotientMap π)
    (a : C(Y,Z)) (h : ∀ p q, π p = π q → a p = a q) :
    ∃ f : C(X,Z), ∀ p, a p = f (π p) := by
  choose s hs using hπ.surjective
  have e (p) : a p = a (s (π p)) := h p _ (hs _).symm
  exact ⟨⟨a ∘ s,hπ.continuous_iff.mpr (a.continuous.congr e)⟩,e⟩
end Projection

/-- Taking all columns simultaneously intertwines the diagonal action
with the product action. It descends to the map classifying the lines. -/
lemma constructFlag (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (Q : PrincipalBundle (T K r) (Base K r) (Total K r))
    (U : PrincipalBundle (isometryGroup K r) (B K r) (E K r))
    (hp : Standard P) (hq : ProductModel P Q) (hu : Standard U)
    {V : JointTopology.VBundle K (B K r)} {m : V.Metric}
    (L : Link (isometryGroup K r).subtype U V (some m)) :
    ∃ (D : PrincipalBundle (T K r) (Flag V) (E K r))
      (f : C(Flag V,Base K r)) (a : PrincipalMap D Q f),
      Geometry U V m L D ∧ NumerablePrincipal D ∧ Factors P D f ∧
      ∀ p i, (a.toFun p i).eval (fun _ => 1) = Grass.columns p i := by
  obtain ⟨π,hπ,inv,orbit,lines⟩ := flagMap L
  let a : C(E K r,Total K r) := ⟨column,continuous_pi column_cont⟩
  have eqv (p g) : a ((action U).act p g) = Q.action.act (a p) g := by
    rw [hq.2.1,hp.2.1]
    change a (U.action.act p (diagonal g)) = _
    rw [hu.2.1]
    exact funext (column_act p g)
  obtain ⟨f,ef⟩ := descend π hπ ⟨_,Q.continuous_proj.comp a.continuous⟩ (by
    intro p q h
    obtain ⟨g,rfl⟩ := orbit p q h
    change Q.proj (a p) = Q.proj (a ((action U).act p g))
    rw [eqv,Q.proj_act])
  change ∀ p, Q.proj (a p) = f (π p) at ef
  obtain ⟨D,pr,ac,n,F⟩ := fromCoordinates P hp.2.2.1 π (action U) hπ
    (action_cont U) inv orbit f a
    (fun p i => by rw [← ef,hq.1]) (fun p g i => by rw [eqv,hq.2.1])
  let l : PrincipalMap D Q f := ⟨a,fun p => by rw [pr]; exact ef p,
    fun p g => by rw [ac]; exact eqv p g⟩
  refine ⟨D,f,l,?_,n,F,fun _ _ => rfl⟩
  unfold Geometry
  rw [pr,ac]
  exact ⟨⟨diagHom K r,diagonal_injective,fun g v i => (scalar_eval (g i) (fun _ => v i)).symm,
    fun _ _ => rfl⟩,hπ,fun p q => ⟨orbit p q,by rintro ⟨g,rfl⟩; exact (inv p g).symm⟩,lines⟩

open private JointTopology.Bundles.Comparison.ringBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9

/-- The Stiefel model of EG maps to the product model by taking columns.
The base comparison is a weak equivalence since both totals are weakly
contractible, and hence gives a cohomology ring isomorphism. -/
theorem flag : flagType := by
  intro K _ r hr
  obtain ⟨P,hp⟩ := standardExists K 1 le_rfl
  obtain ⟨Q,hq⟩ := power P hp r
  obtain ⟨U,hu⟩ := standardExists K r hr
  obtain ⟨V,m,hm,⟨L⟩⟩ := ((frameEquivalence K).1 r).2.1 U
  cases m with
  | none => cases hm
  | some m =>
    obtain ⟨D,f,a,h,n,F,ha⟩ := constructFlag P Q U hp hq hu L
    have weak := Comparison.weakBase D Q n hq.2.2.1 (Grass.weakStiefel K r)
      (weakTotal K r) f a
    exact ⟨P,Q,U,V,m,L,D,f,a,hp,hq,hu,h,n,F,ha,weak,fun R _ μ =>
      JointTopology.Bundles.Comparison.ringBij _ (Comparison.weakChains f weak) R μ⟩

end JointTopology.Bundles.TorusLines
