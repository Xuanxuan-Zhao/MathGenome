import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBarCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBar

noncomputable section
open P202.Cellular CategoryTheory JointTopology.Realization Topology Convexity Set
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.Bar
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 800000

omit [Group G] in
lemma reduced (n : ℕ) (x : Fin (n+2) → G) :
    x ∈ (strings G).nonDegenerate (n+1) ↔ ∀ i : Fin (n+1), x i.castSucc ≠ x i.succ := by
  erw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
  constructor
  · intro h i e
    apply h
    refine mem_iUnion.mpr ⟨i, fun j => x (i.castSucc.succAbove j), ?_⟩
    funext j
    change x (i.castSucc.succAbove (i.predAbove j)) = x j
    by_cases hj : j = i.castSucc
    · subst j
      simpa using e.symm
    rw [Fin.succAbove_predAbove hj]
  · intro h hx
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hx
    apply h i
    change y (i.predAbove i.castSucc) = y (i.predAbove i.succ)
    simp

lemma proj_nd (n : ℕ) (x : (strings G) _⦋n⦌) :
    (projection G).app _ x ∈ (orbits G).nonDegenerate n ↔ x ∈ (strings G).nonDegenerate n := by
  constructor
  · exact fun h d => h (SSet.degenerate_app_apply d (projection G))
  intro hx d
  obtain ⟨m,hm,f,y,e⟩ := d
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  obtain ⟨g,hg⟩ := Quotient.exact (s := orbit G _) e
  exact hx ⟨m,hm,f,fun j => y j * g,funext hg⟩

lemma vertex_chart (G : Type u) [Group G] :
    identityVertex G = chart (strings G) 0 (fun _ => 1) default := by
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objMk (OrderHom.id)
  unfold identityVertex
  rw [Subsingleton.elim (default : |(Δ[0] : SSet.{u})|) (chart Δ[0] 0 a default), chart_natural]
  rfl

theorem bar_cells : CoverSpec.cells.{u} := by
  refine ⟨cwTheorem, fun G _ => ⟨reduced, proj_nd, default, vertex_chart G, ?_⟩⟩
  unfold vertex barMap
  erw [vertex_chart, chart_natural]

theorem bar_natural : CoverSpec.natural.{u} := by
  constructor
  · intro G _
    have e : mapStrings (MonoidHom.id G) = 𝟙 _ := rfl
    have b : mapOrbits (MonoidHom.id G) = 𝟙 _ := by
      ext n x
      exact Quotient.inductionOn x (fun _ => rfl)
    unfold mapE mapB
    rw [e,b,SSet.toTop.map_id,SSet.toTop.map_id]
    trivial
  intro G H _ _ f
  have e : mapE f (identityVertex G) = identityVertex H := by
    unfold mapE
    erw [vertex_chart, vertex_chart, chart_natural]
    exact congrArg (fun x => chart (strings H) 0 x default) (funext fun _ => map_one f)
  have p (x) : barMap H (mapE f x) = mapB f (barMap G x) := by
    have h : mapStrings f ≫ projection H = projection G ≫ mapOrbits f := rfl
    exact ConcreteCategory.congr_hom (show mapE f ≫ barMap H = barMap G ≫ mapB f by
      unfold mapE barMap mapB
      rw [← Functor.map_comp,h,Functor.map_comp]) x
  refine ⟨e, by unfold vertex; rw [← p,e], p, ?_, ?_⟩
  · intro x g
    have h : translate G g ≫ mapStrings f = mapStrings f ≫ translate H (f g) := by
      ext n y
      funext i
      exact map_mul f (y i) g
    exact ConcreteCategory.congr_hom (show SSet.toTop.map (translate G g) ≫ mapE f =
        mapE f ≫ SSet.toTop.map (translate H (f g)) by
      unfold mapE
      rw [← Functor.map_comp,h,Functor.map_comp]) x
  · intro K _ k
    have h : mapOrbits (k.comp f) = mapOrbits f ≫ mapOrbits k := by
      ext n x
      exact Quotient.inductionOn x (fun _ => rfl)
    unfold mapE mapB
    rw [← Functor.map_comp, ← Functor.map_comp,h]
    exact ⟨rfl,rfl⟩

lemma act_chart (n) (x : (strings G) _⦋n⦌) t (g : G) :
    (action G).act (chart (strings G) n x t) g =
      chart (strings G) n ((translate G g).app _ x) t :=
  chart_natural (translate G g) n x t

lemma proj_chart (n) (x : (strings G) _⦋n⦌) t :
    barMap G (chart (strings G) n x t) =
      chart (orbits G) n ((projection G).app _ x) t :=
  chart_natural (projection G) n x t

lemma proj_act (x : EG G) (g : G) : barMap G ((action G).act x g) = barMap G x := by
  obtain ⟨⟨n,y,t⟩,rfl⟩ := (quotientTheorem (strings G)).1.surjective x
  unfold project
  dsimp only
  rw [act_chart,proj_chart,proj_chart]
  exact congrArg (fun z => chart (orbits G) n z t)
    (Quotient.sound (s := orbit G _) ⟨g⁻¹, fun i => mul_inv_cancel_right (y i) g⟩)

lemma fiber (x y : EG G) : barMap G x = barMap G y ↔ ∃! g, (action G).act x g = y := by
  refine ⟨?_, fun ⟨g,h,_⟩ => h ▸ (proj_act x g).symm⟩
  obtain ⟨⟨n,a,t⟩,rfl⟩ := (interiorTheorem (strings G)).surjective x
  obtain ⟨⟨m,b,s⟩,rfl⟩ := (interiorTheorem (strings G)).surjective y
  dsimp only [evaluate]
  rw [proj_chart,proj_chart]
  intro h
  let A : (orbits G).nonDegenerate n := ⟨_,(proj_nd _ _).mpr a.property⟩
  let B : (orbits G).nonDegenerate m := ⟨_,(proj_nd _ _).mpr b.property⟩
  have eq := (interiorTheorem (orbits G)).injective (a₁ := ⟨n,A,t⟩) (a₂ := ⟨m,B,s⟩) h
  obtain rfl : n = m := congrArg Sigma.fst eq
  have he : (A,t) = (B,s) := eq_of_heq (Sigma.mk.inj eq).2
  obtain rfl : t = s := congrArg Prod.snd he
  obtain ⟨g,hg⟩ := Quotient.exact (s := orbit G _) (congrArg (fun z => z.1.val) he)
  refine ⟨g, (act_chart _ _ _ _).trans (congrArg (fun z => chart (strings G) n z t.val)
    (funext hg)), ?_⟩
  intro k hk
  rw [act_chart] at hk
  let c : (strings G).nonDegenerate n := ⟨(translate G k).app _ a.val, by
    apply (proj_nd _ _).mp
    have e : (projection G).app _ ((translate G k).app _ a.val) = A.val :=
      Quotient.sound (s := orbit G _) ⟨k⁻¹, fun i => mul_inv_cancel_right (a.val i) k⟩
    rw [e]
    exact A.property⟩
  have ee := (interiorTheorem (strings G)).injective (a₁ := ⟨n,c,t⟩) (a₂ := ⟨n,b,t⟩) hk
  have ec : (c,t) = (b,t) := eq_of_heq (Sigma.mk.inj ee).2
  exact mul_left_cancel ((show a.val 0 * k = b.val 0 from
    congrArg (fun z => z.1.val 0) ec).trans (hg 0).symm)

lemma bar_quotient_map (G : Type u) [Group G] : IsQuotientMap (barMap G) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun U => ?_, ?_⟩
  · constructor
    · intro h
      apply (quotientTheorem (orbits G)).1.isCoinducing.isOpen_preimage.mp
      apply isOpen_sigma_iff.mpr
      intro n
      apply isOpen_sigma_iff.mpr
      intro x
      obtain ⟨y,rfl⟩ := Quotient.exists_rep x
      change IsOpen (chart (orbits G) n ((projection G).app _ y) ⁻¹' U)
      rw [show ⇑(chart (orbits G) n ((projection G).app _ y)) =
        barMap G ∘ chart (strings G) n y from funext fun t => (proj_chart n y t).symm]
      exact h.preimage (chart (strings G) n y).continuous
    · exact fun h => h.preimage (barMap G).hom.continuous
  · intro x
    obtain ⟨⟨n,y,t⟩,rfl⟩ := (quotientTheorem (orbits G)).1.surjective x
    obtain ⟨z,rfl⟩ := Quotient.exists_rep y
    exact ⟨_,proj_chart n z t⟩

omit [Group G] in
lemma descent {Y : Type*} (F : Pieces (strings G) → Y)
    (h : ∀ {m n} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (strings G) _⦋n⦌) (t : StandardSimplex m),
      F ⟨m,(strings G).map f.op x,t⟩ = F ⟨n,x,t.map f⟩) :
    ∃ g : EG G → Y, ∀ a, g (project (strings G) a) = F a := by
  choose r hr using (quotientTheorem (strings G)).1.surjective
  refine ⟨F ∘ r, fun a => ?_⟩
  suffices ∀ a b, project (strings G) a = project (strings G) b → F a = F b from
    this _ _ (hr _)
  intro a b e
  have d := ((quotientTheorem (strings G)).2 a b).mp e
  clear e
  induction d with
  | rel _ _ h' => cases h' with | map f x t => exact h f x t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem labelMeasure (G : Type u) [Group G] :
    ∃ μ : C(EG G, StdSimplex ℝ G), ∀ x g,
      μ ((action G).act x g) = (μ x).map (Equiv.mulRight g) := by
  obtain ⟨μ,hμ⟩ := descent (G := G) (fun a => a.2.2.map a.2.1)
    (by intro m n f x t; exact (StdSimplex.map_map t f x).symm)
  have hc : Continuous μ := by
    apply (quotientTheorem (strings G)).1.continuous_iff.mpr
    rw [show μ ∘ project (strings G) = _ from funext hμ]
    exact continuous_sigma_iff.mpr fun n => continuous_sigma_iff.mpr fun x =>
      StdSimplex.continuous_map ℝ x
  refine ⟨⟨μ,hc⟩, fun x g => ?_⟩
  obtain ⟨⟨n,y,t⟩,rfl⟩ := (quotientTheorem (strings G)).1.surjective x
  change μ ((action G).act (chart (strings G) n y t) g) =
    (μ (project (strings G) ⟨n,y,t⟩)).map _
  rw [act_chart,hμ]
  exact (hμ ⟨n,(translate G g).app _ y,t⟩).trans (StdSimplex.map_map t y (Equiv.mulRight g)).symm

lemma act_cont (g : G) : Continuous fun x => (action G).act x g :=
  (SSet.toTop.map (translate G g)).hom.continuous

lemma separate_one (x : EG G) (g : G) :
    ∃ V : Set (EG G), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, (action G).act y g ∈ V → g = 1 := by
  by_cases h : g = 1
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => h⟩
  have := hausdorff (strings G)
  have ne : x ≠ (action G).act x g := fun e =>
    h (((fiber x x).mp rfl).unique e.symm ((action G).act_one x))
  obtain ⟨U,V,hU,hV,hx,hy,d⟩ := t2_separation ne
  exact ⟨U ∩ (fun y => (action G).act y g) ⁻¹' V,hU.inter (hV.preimage (act_cont g)),
    ⟨hx,hy⟩,fun y a b => (Set.disjoint_left.mp d b.1 a.2).elim⟩

omit [Group G] in
lemma sum_bound (w : StdSimplex ℝ G) (S : Finset G) :
    ∑ a ∈ S, w.weights a ≤ 1 := by
  classical
  have h := w.total
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := S)) _ (by simp)] at h
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun i _ _ => w.nonneg i)) h.le

lemma slice (x : EG G) : ∃ U : Set (EG G), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, ∀ g, (action G).act y g ∈ U → g = 1 := by
  classical
  obtain ⟨μ,hμ⟩ := labelMeasure G
  let S := (μ x).weights.support
  let W (y : EG G) := ∑ a ∈ S, (μ y).weights a
  have hc : Continuous W := continuous_finsetSum _ fun a _ =>
    (StdSimplex.continuous_weights_apply ℝ a).comp μ.continuous
  have hx : W x = 1 := (μ x).total
  choose V ho hv hd using separate_one x
  let T := (S ×ˢ S).image (fun p => p.1⁻¹ * p.2)
  refine ⟨{y | 1/2 < W y} ∩ ⋂ g ∈ T, V g,
    (isOpen_lt continuous_const hc).inter (isOpen_biInter_finset fun g _ => ho g),
    ⟨show 1/2 < W x by rw [hx]; norm_num, mem_iInter₂.mpr fun g _ => hv g⟩, ?_⟩
  intro y hy g hz
  by_cases hg : g ∈ T
  · exact hd g y (mem_iInter₂.mp hy.2 g hg) (mem_iInter₂.mp hz.2 g hg)
  let e := (Equiv.mulRight g).symm
  have dis : Disjoint S (S.image e) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hbS,rfl⟩ := Finset.mem_image.mp hb
    apply hg
    refine Finset.mem_image.mpr ⟨(e b,b),Finset.mem_product.mpr ⟨ha,hbS⟩,?_⟩
    change (b * g⁻¹)⁻¹ * b = g
    simp [mul_assoc]
  have h := sum_bound (μ y) (S ∪ S.image e)
  rw [Finset.sum_union dis, Finset.sum_image e.injective.injOn] at h
  have h1 : 1/2 < W y := hy.1
  have h2 : 1/2 < W ((action G).act y g) := hz.1
  unfold W at h1 h2
  simp only [hμ,StdSimplex.weights_map,Finsupp.mapDomain_equiv_apply] at h2
  change (∑ a ∈ S, (μ y).weights a) +
    (∑ a ∈ S, (μ y).weights ((Equiv.mulRight g).symm a)) ≤ 1 at h
  linarith

theorem bar_quotient : CoverSpec.quotient.{u} :=
  fun G _ => ⟨bar_quotient_map G,fiber,slice⟩

lemma bar_open (G : Type u) [Group G] : IsOpenMap (barMap G) := by
  intro U hU
  apply (bar_quotient_map G).isCoinducing.isOpen_preimage.mp
  have e : barMap G ⁻¹' (barMap G '' U) =
      ⋃ g : G, (fun y => (action G).act y g) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨g,rfl,_⟩ := (fiber x y).mp h.symm
      exact mem_iUnion.mpr ⟨g,hy⟩
    · intro h
      obtain ⟨g,hg⟩ := mem_iUnion.mp h
      exact ⟨_,hg,proj_act x g⟩
  rw [e]
  exact isOpen_iUnion fun g => hU.preimage (act_cont g)

open Specs.Geo0702.Core.Principal

lemma local_section (b : BG G) :
    ∃ V : Set (BG G), IsOpen V ∧ b ∈ V ∧ ∃ s : C(V,EG G),
      (∀ v, barMap G (s v) = v.val) ∧ IsOpen (range s) := by
  obtain ⟨x,rfl⟩ := (bar_quotient_map G).surjective b
  obtain ⟨U,ho,hx,hd⟩ := slice x
  let V := barMap G '' U
  let f : U → V := fun p => ⟨barMap G p.val,mem_image_of_mem _ p.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      obtain ⟨g,hg,_⟩ := (fiber p.val q.val).mp (congrArg Subtype.val h)
      have eg := hd p.val p.property g (hg.symm ▸ q.property)
      rw [eg,(action G).act_one] at hg
      exact Subtype.ext hg
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  have hc : Continuous f :=
    ((bar_quotient_map G).continuous.comp continuous_subtype_val).subtype_mk _
  have hop : IsOpenMap f := ((bar_open G).domRestrict ho).codRestrict _
  let e := (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hc hop
  refine ⟨V,bar_open G U ho,mem_image_of_mem _ hx,
    ⟨fun v => (e.symm v).val,continuous_subtype_val.comp e.symm.continuous⟩,
    fun v => congrArg Subtype.val (e.apply_symm_apply v), ?_⟩
  change IsOpen (range (Subtype.val ∘ e.symm))
  rw [e.symm.surjective.range_comp,Subtype.range_val]
  exact ho

variable [TopologicalSpace G] [DiscreteTopology G]

lemma principal_chart (b : BG G) :
    ∃ c : PrincipalChart (⇑(barMap G)) (action G), b ∈ c.baseSet := by
  obtain ⟨V,hV,hb,s,hs,ho⟩ := local_section b
  let P := barMap G ⁻¹' V
  let π : P → V := fun p => ⟨barMap G p.val,p.property⟩
  have h (p : P) := (fiber (s (π p)) p.val).mp (hs (π p))
  choose d hd using fun p => (h p).exists
  have unique (p : P) (g : G) (e : (action G).act (s (π p)) g = p.val) :
      d p = g := (h p).unique (hd p) e
  have hc : Continuous d := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro p
    refine ⟨(fun q : P => (action G).act q.val (d p)⁻¹) ⁻¹' range s,
      ho.preimage ((act_cont _).comp continuous_subtype_val), ⟨π p,?_⟩,?_⟩
    · calc
        _ = (action G).act ((action G).act (s (π p)) (d p)) (d p)⁻¹ := by
          rw [(action G).act_mul,mul_inv_cancel,(action G).act_one]
        _ = _ := by rw [hd]
    · rintro q ⟨v,hv⟩
      have ev : v = π q := Subtype.ext ((hs v).symm.trans
        ((congrArg (fun z => barMap G z) hv).trans (proj_act _ _)))
      subst v
      apply unique
      rw [hv,(action G).act_mul,inv_mul_cancel,(action G).act_one]
  let inv : V × G → P := fun z => ⟨(action G).act (s z.1) z.2,
    show barMap G _ ∈ V by rw [proj_act,hs]; exact z.1.property⟩
  have ei (z : V × G) : π (inv z) = z.1 :=
    Subtype.ext ((proj_act _ _).trans (hs _))
  let e : P ≃ₜ V × G :=
    { toFun := fun p => (π p,d p)
      invFun := inv
      left_inv := fun p => Subtype.ext (hd p)
      right_inv := fun z => Prod.ext (ei z) (unique (inv z) z.2 (by rw [ei]))
      continuous_toFun :=
        (((bar_quotient_map G).continuous.comp continuous_subtype_val).subtype_mk _).prodMk hc
      continuous_invFun := continuous_prod_of_discrete_right.mpr fun g =>
        ((act_cont g).comp s.continuous).subtype_mk _ }
  refine ⟨⟨V,hV,e,fun _ => rfl,?_⟩,hb⟩
  intro p g hg
  let q : P := ⟨(action G).act p.val g,hg⟩
  have eq : π q = π p := Subtype.ext (proj_act _ _)
  apply unique q (d p * g)
  rw [eq,← (action G).act_mul,hd]

theorem bar_principal : CoverSpec.principal.{u} := by
  intro G _ _ _
  constructor
  · intro b
    obtain ⟨c,hc⟩ := principal_chart b
    have h : IsEvenlyCovered (barMap G) b G :=
      ⟨inferInstance,c.baseSet,hc,c.isOpen_baseSet,
        c.isOpen_baseSet.preimage (bar_quotient_map G).continuous,c.trivialization,c.over_base⟩
    exact h.to_isEvenlyCovered_preimage
  · refine ⟨⟨inferInstance,barMap G,(bar_quotient_map G).continuous,action G,
      continuous_prod_of_discrete_right.mpr act_cont,proj_act,univ,?_⟩,rfl,rfl⟩
    intro b
    obtain ⟨c,hc⟩ := principal_chart b
    exact ⟨c,mem_univ _,hc⟩

end JointTopology.Homotopy.Bar
set_option maxHeartbeats 250000
namespace JointTopology.Homotopy.Bar

open scoped unitInterval
variable {G : Type u} [Group G] {m n : ℕ}

def prependMap (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons 0 (fun i => (f i).succ), by
    intro i j h
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos i) h))
      | succ j =>
        simp only [Fin.cons_succ,Fin.succ_le_succ_iff]
        exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

def extra (x : (strings G) _⦋n⦌) : (strings G) _⦋n+1⦌ := Fin.cons 1 x

lemma extra_map (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (strings G) _⦋n⦌) :
    extra ((strings G).map f.op x) = (strings G).map (prependMap f).op (extra x) := by
  funext i
  cases i using Fin.cases <;> rfl

def insertWeight (s : I) (t : StandardSimplex n) : StandardSimplex (n+1) :=
  convexCombPair (R := ℝ) (unitInterval.symm s) s (unitInterval.nonneg _)
    (unitInterval.nonneg _) (by simp) (t.map Fin.succ) (.single 0)

lemma insert_map (f : ⦋m⦌ ⟶ ⦋n⦌) (s : I) (t : StandardSimplex m) :
    (insertWeight s t).map (prependMap f) = insertWeight s (t.map f) := by
  have e : (fun i : Fin (m+1) => prependMap f i.succ) = fun i => (f i).succ := by
    funext i
    rfl
  have z : prependMap f 0 = 0 := rfl
  unfold insertWeight
  rw [(StdSimplex.isAffineMap_map ℝ (prependMap f)).map_convexCombPair,
    StdSimplex.map_single,z,StdSimplex.map_map,StdSimplex.map_map,e]

lemma insert_cont (n : ℕ) :
    Continuous (fun p : StandardSimplex n × I => insertWeight p.2 p.1) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  unfold Function.comp insertWeight
  refine continuous_pi fun i => ?_
  simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := (StdSimplex.continuous_weights_apply ℝ i).comp
    ((StdSimplex.continuous_map ℝ (Fin.succ : Fin (n+1) → Fin (n+2))).comp
      (continuous_fst : Continuous (@Prod.fst (StandardSimplex n) I)))
  exact Continuous.add (Continuous.mul (by fun_prop) hc) (by fun_prop)

def contractPiece (x : (strings G) _⦋n⦌) : C(StandardSimplex n, C(I, EG G)) :=
  ((chart (strings G) (n+1) (extra x)).comp
    (⟨_,insert_cont n⟩ : C(StandardSimplex n × I, StandardSimplex (n+1)))).curry

lemma contract_glue (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (strings G) _⦋n⦌) (t : StandardSimplex m) :
    contractPiece ((strings G).map f.op x) t = contractPiece x (t.map f) := by
  ext s
  change chart (strings G) _ (extra ((strings G).map f.op x)) (insertWeight s t) =
    chart (strings G) _ (extra x) (insertWeight s (t.map f))
  rw [extra_map,chart_map,insert_map]

lemma contract_start (x : (strings G) _⦋n⦌) (t : StandardSimplex n) :
    contractPiece x t 0 = chart (strings G) n x t := by
  let f : ⦋n⦌ ⟶ ⦋n+1⦌ := SimplexCategory.mkHom ⟨Fin.succ,fun _ _ => Fin.succ_le_succ_iff.mpr⟩
  have e : (strings G).map f.op (extra x) = x := by
    funext i
    rfl
  have h := chart_map (X := strings G) f (extra x) t
  rw [e] at h
  have eq : insertWeight 0 t = t.map f := by
    change insertWeight 0 t = t.map Fin.succ
    simp [insertWeight]
  exact (congrArg (chart (strings G) _ (extra x)) eq).trans h.symm

lemma contract_end (x : (strings G) _⦋n⦌) (t : StandardSimplex n) :
    contractPiece x t 1 = identityVertex G := by
  let f := SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0
  have h := chart_map (X := strings G) f (extra x) (StdSimplex.single 0)
  rw [StdSimplex.map_single,Subsingleton.elim (StdSimplex.single 0 : StandardSimplex 0) default] at h
  rw [vertex_chart]
  have eq : insertWeight 1 t = StdSimplex.single (f 0) := by
    change insertWeight 1 t = StdSimplex.single 0
    simp [insertWeight]
  exact (congrArg (chart (strings G) _ (extra x)) eq).trans h.symm

theorem bar_contraction : CoverSpec.contraction.{u} := by
  intro G _
  obtain ⟨F,hF⟩ := descent (G := G) (fun a => contractPiece a.2.1 a.2.2)
    (fun f x t => contract_glue f x t)
  have hc : Continuous F := by
    apply (quotientTheorem (strings G)).1.continuous_iff.mpr
    rw [show F ∘ project (strings G) = _ from funext hF]
    refine continuous_sigma_iff.mpr fun n => continuous_sigma_iff.mpr fun x => ?_
    exact (contractPiece x).continuous
  have H : ContinuousMap.Homotopic (ContinuousMap.id (EG G))
      (ContinuousMap.const _ (identityVertex G)) := by
    refine ⟨⟨⟨fun p => F p.2 p.1,
      (ContinuousMap.continuous_uncurry_of_continuous ⟨F,hc⟩).comp continuous_swap⟩,?_,?_⟩⟩
    · intro x
      obtain ⟨a,rfl⟩ := (quotientTheorem (strings G)).1.surjective x
      exact (DFunLike.congr_fun (hF a) 0).trans (contract_start _ _)
    · intro x
      obtain ⟨a,rfl⟩ := (quotientTheorem (strings G)).1.surjective x
      exact (DFunLike.congr_fun (hF a) 1).trans (contract_end _ _)
  exact ⟨(contractible_iff_id_nullhomotopic _).mpr ⟨_,H⟩,H⟩

end JointTopology.Homotopy.Bar
