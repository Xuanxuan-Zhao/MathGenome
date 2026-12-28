import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteSupport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

noncomputable section
open CategoryTheory Convexity Function
open scoped Simplicial
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (chart InteriorPoint CellPoint cellEval)
universe u
namespace Support
set_option backward.isDefEq.respectTransparency false
abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {m n k : ℕ} {X : SSet.{u}}

lemma hit (f : ⦋m⦌ ⟶ ⦋n⦌) (t : InteriorPoint m) (i : Fin (m+1)) :
    0 < (t.val.map f).weights (f i) := by
  rw [affineWeights]
  apply Finset.sum_pos' 
  · intro j _
    split
    · exact t.val.nonneg j
    · exact le_rfl
  · exact ⟨i,Finset.mem_univ _,by simp [t.property i]⟩

def push (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (t : InteriorPoint m) : InteriorPoint n :=
  ⟨t.val.map f, fun j => by
    obtain ⟨i,rfl⟩ := (SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi f)) j
    exact hit f t i⟩

lemma face (t : D n) : ∃ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f) (s : InteriorPoint m),
    s.val.map f = t := by
  classical
  have hn : t.weights.support.card ≠ 0 := by
    intro h
    have e := t.total
    rw [Finsupp.sum,Finset.card_eq_zero.mp h,Finset.sum_empty] at e
    exact zero_ne_one e
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let e := t.weights.support.orderEmbOfFin hm
  let f := SimplexCategory.mkHom e.toOrderHom
  have hf : Injective f := e.injective
  let r := invFun (⇑f)
  have he : (t.map r).map f = t := by
    rw [← StdSimplex.map_comp]
    apply StdSimplex.ext
    change t.weights.mapDomain _ = _
    refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
    intro i hi
    apply invFun_eq
    change i ∈ Set.range e
    rw [Finset.range_orderEmbOfFin]
    exact hi
  refine ⟨m,f,SimplexCategory.mono_iff_injective.mpr hf,⟨t.map r,?_⟩,he⟩
  intro i
  have h : 0 < t.weights (f i) := lt_of_le_of_ne (t.nonneg _) (Ne.symm
    (Finsupp.mem_support_iff.mp (t.weights.support.orderEmbOfFin_mem hm i)))
  conv at h => rhs; rw [← he]
  exact (Finsupp.mapDomain_apply_of_injective hf (t.map r).weights i) ▸
    (show 0 < (t.map r).weights.mapDomain f (f i) from h)

lemma liftFace (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : InteriorPoint m)
    (g : ⦋k⦌ ⟶ ⦋n⦌) (t : InteriorPoint k) (h : t.val.map g = s.val.map f) :
    ∃ (e : ⦋k⦌ ⟶ ⦋m⦌) (_ : Epi e), e ≫ f = g ∧ t.val.map e = s.val := by
  have hf := SimplexCategory.mono_iff_injective.mp (inferInstance : Mono f)
  have hfg (i : Fin (k+1)) : ∃ j, f j = g i := by
    by_contra hn
    have hi := hit g t i
    rw [h] at hi
    exact hi.ne' (Finsupp.mapDomain_of_notMem_range s.val.weights _ hn)
  choose a ha using hfg
  have hm : Monotone a := by
    intro i j hij
    apply (SimplexCategory.Hom.toOrderHom f).monotone.strictMono_of_injective hf |>.le_iff_le.mp
    change f _ ≤ f _
    rw [ha,ha]
    exact (SimplexCategory.Hom.toOrderHom g).monotone hij
  let e := SimplexCategory.mkHom ⟨a,hm⟩
  have he : e ≫ f = g := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext ha))
  have eq : t.val.map e = s.val := by
    have H : (t.val.map e).map f = s.val.map f := by
      rw [← StdSimplex.map_comp]
      change t.val.map (e ≫ f) = _
      rw [he,h]
    apply StdSimplex.ext
    exact Finsupp.mapDomain_injective hf (congrArg StdSimplex.weights H)
  refine ⟨e,SimplexCategory.epi_iff_surjective.mpr ?_,he,eq⟩
  intro i
  by_contra hn
  have hi := s.property i
  rw [← eq] at hi
  exact hi.ne' (Finsupp.mapDomain_of_notMem_range t.val.weights _ hn)

def core (x : X _⦋n⦌) (s : InteriorPoint n) : CellPoint X :=
  let a := (uniqueDecomposition X n x).exists.choose
  have : Epi a.2.1 := (uniqueDecomposition X n x).exists.choose_spec.1
  ⟨_,a.2.2,push a.2.1 s⟩

lemma core_eq (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (x : X.nonDegenerate n) (s : InteriorPoint m) :
    core (X.map f.op x.val) s = ⟨n,x,push f s⟩ := by
  let p := uniqueDecomposition X m (X.map f.op x.val)
  have h : p.exists.choose = ⟨n,f,x⟩ := p.unique p.exists.choose_spec ⟨inferInstance,rfl⟩
  let F (a : Σ k, (⦋m⦌ ⟶ ⦋k⦌) × X.nonDegenerate k) (ha : Epi a.2.1) :
      CellPoint X := ⟨_,a.2.2,push a.2.1 s⟩
  change F p.exists.choose p.exists.choose_spec.1 = _
  have aux (b : Σ k, (⦋m⦌ ⟶ ⦋k⦌) × X.nonDegenerate k) (hb : Epi b.2.1) (eq : b = (⟨n,f,x⟩ : Σ k, (⦋m⦌ ⟶ ⦋k⦌) × X.nonDegenerate k)) : F b hb = ⟨n,x,push f s⟩ := by subst b; rfl
  exact aux _ _ h

lemma core_map (e : ⦋k⦌ ⟶ ⦋m⦌) [Epi e] (x : X _⦋m⦌) (s : InteriorPoint k) :
    core (X.map e.op x) s = core x (push e s) := by
  obtain ⟨n,f,hf,y,rfl⟩ := X.exists_nonDegenerate x
  rw [← Functor.map_comp_apply,← op_comp,core_eq,core_eq]
  congr 2
  apply Subtype.ext
  exact StdSimplex.map_comp s.val e f

def normPt (x : X _⦋n⦌) (t : D n) : CellPoint X :=
  let a := (face t).choose_spec
  core (X.map a.choose.op x) a.choose_spec.choose_spec.choose

lemma norm_map_pos (g : ⦋k⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : InteriorPoint k) :
    normPt x (t.val.map g) = core (X.map g.op x) t := by
  let a := (face (t.val.map g)).choose_spec
  let f := a.choose
  have : Mono f := a.choose_spec.choose
  let s := a.choose_spec.choose_spec.choose
  obtain ⟨e,he,hg,ht⟩ := liftFace f s g t a.choose_spec.choose_spec.choose_spec.symm
  change core (X.map f.op x) s = _
  conv => rhs; rw [← hg,op_comp,Functor.map_comp_apply,core_map]
  exact congrArg _ (Subtype.ext ht.symm)

lemma norm_map (g : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : D m) :
    normPt (X.map g.op x) t = normPt x (t.map g) := by
  obtain ⟨k,f,hf,s,rfl⟩ := face t
  rw [norm_map_pos,← StdSimplex.map_comp]
  change _ = normPt x (s.val.map (f ≫ g))
  rw [norm_map_pos,op_comp,Functor.map_comp_apply]

abbrev ev (x : X _⦋n⦌) (t : D n) := chart X x (ULift.up t)

lemma ev_map (g : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : D m) :
    ev (X.map g.op x) t = ev x (t.map g) := by
  unfold ev
  rw [(realizationQuotient X).1]
  rfl

lemma eval_norm (x : X _⦋n⦌) (t : D n) : cellEval X (normPt x t) = ev x t := by
  obtain ⟨k,f,hf,s,rfl⟩ := face t
  rw [norm_map_pos,← ev_map]
  obtain ⟨m,g,hg,y,hy⟩ := X.exists_nonDegenerate (X.map f.op x)
  rw [hy,core_eq,ev_map]
  rfl

lemma norm_epi (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (x : X.nonDegenerate n) (s : InteriorPoint m) :
    normPt (X.map f.op x.val) s.val = ⟨n,x,push f s⟩ := by
  rw [norm_map,norm_map_pos,core_eq]

lemma norm_cell (x : X.nonDegenerate n) (s : InteriorPoint n) :
    normPt x.val s.val = ⟨n,x,s⟩ := by
  have h := norm_epi (𝟙 ⦋n⦌) x s
  rw [op_id,X.map_id] at h
  have e : push (𝟙 ⦋n⦌) s = s := Subtype.ext (StdSimplex.map_id s.val)
  rw [e] at h
  exact h

lemma decode_exists (X : SSet.{u}) : ∃ d : |X| → CellPoint X, ∀ (n : ℕ) (x : X _⦋n⦌) (t : D n), d (ev x t) = normPt x t := by
  let : TopologicalSpace (CellPoint X) := ⊤
  let T := TopCat.of (CellPoint X)
  let c (i : SimplexCategoryᵒᵖ) (x : X.obj i) : SimplexCategory.toTop.obj i.unop ⟶ T :=
    TopCat.ofHom ⟨fun t => normPt x t.down, continuous_top⟩
  have h : ∀ {i j : SimplexCategory} (f : i ⟶ j) (a : X.obj (.op j)),
      c _ (X.map f.op a) = SimplexCategory.toTop.map f ≫ c _ a := by
    rintro ⟨m⟩ ⟨n⟩ f a
    apply ConcreteCategory.hom_ext
    intro t
    exact norm_map f a t.down
  obtain ⟨g,hg,_⟩ := (realizationQuotient X).2 T c h
  exact ⟨fun z => g z,fun n x t => ConcreteCategory.congr_hom (hg _ x) (ULift.up t)⟩

def decode (X : SSet.{u}) := (decode_exists X).choose
lemma decode_ev (x : X _⦋n⦌) (t : D n) : decode X (ev x t) = normPt x t :=
  (decode_exists X).choose_spec n x t

lemma cover (z : |X|) : ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), ev x t = z := by
  obtain ⟨⟨⟨n⟩⟩,x,t,h⟩ := Stair.chart_cover X z
  exact ⟨n,x,t.down,h⟩

lemma decode_cell (p : CellPoint X) : decode X (cellEval X p) = p :=
  (decode_ev p.2.1.val p.2.2.val).trans (norm_cell _ _)

lemma cell_decode (z : |X|) : cellEval X (decode X z) = z := by
  obtain ⟨n,x,t,rfl⟩ := cover z
  rw [decode_ev,eval_norm]

end Support
open Support
theorem uniqueInterior : Specs.JointFoundations.FND08.uniqueInterior.{u} :=
  fun X => ⟨LeftInverse.injective (decode_cell (X := X)), RightInverse.surjective (cell_decode (X := X))⟩
namespace Support
set_option backward.isDefEq.respectTransparency false
variable {m n k : ℕ} {X : SSet.{u}}

lemma ev_cont (x : X _⦋n⦌) : Continuous (ev x) :=
  (chart X x).hom.continuous.comp continuous_uliftUp

lemma closed_charts (S : Set |X|) (h : ∀ (n : ℕ) (x : X _⦋n⦌), IsClosed (ev x ⁻¹' S)) :
    IsClosed S := by
  let T := TopCat.of (ULift.{u} Prop)
  let c (i : SimplexCategoryᵒᵖ) (x : X.obj i) : SimplexCategory.toTop.obj i.unop ⟶ T :=
    TopCat.ofHom ⟨fun t => ULift.up (chart X x t ∉ S), by
      apply continuous_uliftUp.comp
      apply continuous_Prop.mpr
      exact ((h _ x).preimage continuous_uliftDown).isOpen_compl⟩
  obtain ⟨g,hg,_⟩ := (realizationQuotient X).2 T c (by
    intro i j f a
    apply ConcreteCategory.hom_ext
    intro t
    change ULift.up (chart X (X.map f.op a) t ∉ S) = _
    rw [(realizationQuotient X).1]
    rfl)
  have H : (fun z => (g z).down) = fun z => z ∉ S := by
    funext z
    obtain ⟨i,x,t,rfl⟩ := Stair.chart_cover X z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (hg i x) t)
  have hc : Continuous (fun z => (g z).down) := continuous_uliftDown.comp g.hom.continuous
  rw [H] at hc
  exact isOpen_compl_iff.mp (continuous_Prop.mp hc)

lemma closed_cells (S : Set |X|) (h : ∀ (n : ℕ) (x : X.nonDegenerate n),
    ∃ C : Set (D n), IsClosed C ∧ C ⊆ ev x.val ⁻¹' S ∧
      ∀ s : InteriorPoint n, ev x.val s.val ∈ S → s.val ∈ C) : IsClosed S := by
  classical
  apply closed_charts
  intro n x
  let : T2Space (D n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  have H (m : ℕ) (y : X _⦋m⦌) : ∃ C : Set (D m), IsClosed C ∧ C ⊆ ev y ⁻¹' S ∧
      ∀ s : InteriorPoint m, ev y s.val ∈ S → s.val ∈ C := by
    obtain ⟨k,f,hf,z,rfl⟩ := X.exists_nonDegenerate y
    obtain ⟨C,hc,hs,hi⟩ := h k z
    refine ⟨StdSimplex.map f ⁻¹' C,hc.preimage (StdSimplex.continuous_map ℝ f),?_,?_⟩
    · intro t ht
      rw [Set.mem_preimage,ev_map]
      exact hs ht
    · intro s ht
      rw [ev_map] at ht
      exact hi (push f s) ht
  choose C hc hs hi using H
  let I := Σ m : Fin (n+1), (⦋m.val⦌ ⟶ ⦋n⦌)
  let B (i : I) := StdSimplex.map (R := ℝ) i.2 '' C _ (X.map i.2.op x)
  have eq : ev x ⁻¹' S = ⋃ i : I, B i := by
    ext t
    constructor
    · intro ht
      obtain ⟨m,f,hf,s,rfl⟩ := face t
      rw [Set.mem_preimage,← ev_map] at ht
      exact Set.mem_iUnion.mpr ⟨⟨⟨m,Nat.lt_succ_of_le (SimplexCategory.le_of_mono f)⟩,f⟩,
        s.val,hi _ _ s ht,rfl⟩
    · intro ht
      obtain ⟨i,s,hs',rfl⟩ := Set.mem_iUnion.mp ht
      rw [Set.mem_preimage,← ev_map]
      exact hs _ _ hs'
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    ((hc _ _).isCompact.image (StdSimplex.continuous_map ℝ i.2)).isClosed


lemma ev_nat {Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋n⦌) (t : D n) :
    SSet.toTop.map f (ev x t) = ev (f.app _ x) t := by
  have h : chart X x ≫ SSet.toTop.map f = chart Y (f.app _ x) := by
    unfold chart
    rw [Category.assoc,← Functor.map_comp,SSet.yonedaEquiv_symm_comp]
  exact ConcreteCategory.congr_hom h (ULift.up t)

variable (A : X.Subcomplex)

def includeCell (p : CellPoint A.toSSet) : CellPoint X :=
  ⟨p.1,⟨p.2.1.val.val,(SSet.nonDegenerate_iff_of_mono A.ι _).mpr p.2.1.property⟩,p.2.2⟩

lemma include_eval (p : CellPoint A.toSSet) :
    SSet.toTop.map A.ι (cellEval A.toSSet p) = cellEval X (includeCell A p) :=
  ev_nat A.ι p.2.1.val p.2.2.val

lemma include_inj : Injective (includeCell A) := by
  rintro ⟨n,x,t⟩ ⟨m,y,s⟩ h
  obtain rfl : n = m := congrArg Sigma.fst h
  have e := Sigma.mk.inj h
  have e' := eq_of_heq e.2
  have hx : x = y := Subtype.ext (Subtype.ext
    (congrArg (fun p : X.nonDegenerate n × InteriorPoint n => p.1.val) e'))
  have ht : t = s := congrArg Prod.snd e'
  rw [hx,ht]

lemma top_inj : Injective (SSet.toTop.map A.ι) := by
  intro z w
  rw [← cell_decode z,← cell_decode w,include_eval,include_eval]
  intro h
  exact congrArg _ (include_inj A ((uniqueInterior X).1 h))

lemma top_closed : IsClosedMap (SSet.toTop.map A.ι) := by
  intro S hS
  apply closed_cells
  intro n x
  by_cases hx : x.val ∈ A.obj (.op ⦋n⦌)
  · let a : A.toSSet _⦋n⦌ := ⟨x.val,hx⟩
    refine ⟨ev a ⁻¹' S,hS.preimage (ev_cont a),?_,?_⟩
    · intro t ht
      exact ⟨ev a t,ht,ev_nat A.ι a t⟩
    · rintro s ⟨z,hz,he⟩
      have e : z = ev a s.val := top_inj A (he.trans (ev_nat A.ι a s.val).symm)
      change ev a s.val ∈ S
      rwa [← e]
  · refine ⟨∅,isClosed_empty,Set.empty_subset _,?_⟩
    rintro s ⟨z,hz,he⟩
    rw [← cell_decode z,include_eval] at he
    have eq : includeCell A (decode _ z) = ⟨n,x,s⟩ := (uniqueInterior X).1 he
    let mem (p : CellPoint X) := p.2.1.val ∈ A.obj (.op ⦋p.1⦌)
    have h : mem (includeCell A (decode _ z)) := (decode _ z).2.1.val.property
    rw [eq] at h
    exact (hx h).elim
end Support

theorem subspaceRealization : Specs.JointFoundations.FND08.subspaceRealization.{u} :=
  fun _ A => (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (SSet.toTop.map A.ι).hom.continuous (top_inj A) (top_closed A)).isEmbedding

namespace Support
variable {X : SSet.{u}}

def label (z : |X|) : Σ n, X.nonDegenerate n :=
  ⟨(decode X z).1,(decode X z).2.1⟩

lemma label_cell (p : CellPoint X) : label (cellEval X p) = ⟨p.1,p.2.1⟩ := by
  unfold label
  rw [decode_cell]

lemma closed_selection {S : Set |X|} (h : Set.InjOn label S) : IsClosed S := by
  apply closed_cells
  intro n x
  let : T2Space (D n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  let C : Set (D n) := {t | ∃ s : InteriorPoint n, t = s.val ∧ ev x.val s.val ∈ S}
  refine ⟨C,?_,?_,fun s hs => ⟨s,rfl,hs⟩⟩
  · apply Set.Finite.isClosed
    apply Set.Subsingleton.finite
    rintro _ ⟨s,rfl,hs⟩ _ ⟨t,rfl,ht⟩
    have eq : (⟨n,x,s⟩ : CellPoint X) = ⟨n,x,t⟩ := (uniqueInterior X).1
      (h hs ht ((label_cell (X := X) ⟨n,x,s⟩).trans (label_cell (X := X) ⟨n,x,t⟩).symm))
    exact congrArg (fun p : X.nonDegenerate n × InteriorPoint n => p.2.val)
      (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro _ ⟨s,rfl,hs⟩
    exact hs

lemma finite_labels (K : Set |X|) (hK : IsCompact K) : (label '' K).Finite := by
  classical
  let I := label '' K
  have pick (i : I) : ∃ z ∈ K, label z = i.val := i.property
  choose f hf he using pick
  let S := Set.range f
  have inj : Set.InjOn label S := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    rw [he,he] at hij
    exact congrArg f (Subtype.ext hij)
  have hc : IsCompact S := by
    have sub : S ⊆ K := by rintro _ ⟨i,rfl⟩; exact hf i
    simpa only [Set.inter_eq_right.mpr sub] using hK.inter_right (closed_selection inj)
  have hd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    refine ⟨(S \ {y})ᶜ,(closed_selection (inj.mono Set.sdiff_subset)).isOpen_compl,?_⟩
    ext z
    simp only [Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    grind
  apply ((hc.finite hd).image label).subset
  intro i hi
  exact ⟨f ⟨i,hi⟩,Set.mem_range_self _,he ⟨i,hi⟩⟩
end Support

theorem compactSupport : Specs.JointFoundations.FND08.compactSupport.{u} := by
  intro X K hK
  let I := label '' K
  have : Finite I := Set.finite_coe_iff.mpr (finite_labels K hK)
  let B (i : I) := SSet.Subcomplex.ofSimplex i.val.2.val
  let A := ⨆ i, B i
  refine ⟨A,(SSet.finite_iSup_iff B).mpr (fun i => by unfold B; infer_instance),?_⟩
  intro z hz
  let i : I := ⟨label z,z,hz,rfl⟩
  let p := decode X z
  have h : p.2.1.val ∈ A.obj (.op ⦋p.1⦌) :=
    (SSet.Subcomplex.ofSimplex_le_iff _ _).mp (le_iSup B i)
  let a : A.toSSet _⦋p.1⦌ := ⟨_,h⟩
  exact ⟨ev a p.2.2.val,(ev_nat A.ι a p.2.2.val).trans (cell_decode z)⟩


namespace Support
variable {m n : ℕ} {X : SSet.{u}}

def center (n : ℕ) : InteriorPoint n :=
  ⟨StdSimplex.barycenter,fun i => by
    rw [StdSimplex.weights_barycenter_apply]
    simp only [Fintype.card_fin]; positivity⟩

/-- Moving halfway from an interior point towards a vertex stays in the interior. -/
def towards (s : InteriorPoint m) (i : Fin (m+1)) : InteriorPoint m := by
  let w := (1/2 : ℝ) • s.val.weights + Finsupp.single i (1/2 : ℝ)
  have hp (j) : 0 < w j := by
    simp only [w,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    have := s.property j
    split <;> positivity
  refine ⟨⟨w,fun j => (hp j).le,?_⟩,hp⟩
  have h := s.val.total
  rw [Finsupp.sum_fintype _ _ (by simp)] at h ⊢
  simp only [w,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,h,Finsupp.single_apply]
  norm_num

lemma recover (f g : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ∀ s : InteriorPoint m, s.val.map f = s.val.map g) : f = g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  let s := center m
  have e : s.val.weights.mapDomain f = s.val.weights.mapDomain g :=
    congrArg StdSimplex.weights (h s)
  have a := congrArg StdSimplex.weights (h (towards s i))
  simp only [towards,StdSimplex.map,Finsupp.mapDomain_add,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,e,add_right_inj] at a
  change f i = g i
  by_contra ne
  have b := DFunLike.congr_fun a (g i)
  norm_num [Finsupp.single_apply,ne] at b

lemma ev_inj (x y : X _⦋m⦌) (h : ∀ t, ev x t = ev y t) : x = y := by
  obtain ⟨n,f,hf,a,rfl⟩ := X.exists_nonDegenerate x
  obtain ⟨k,g,hg,b,rfl⟩ := X.exists_nonDegenerate y
  have H (t : InteriorPoint m) :
      (⟨n,a,push f t⟩ : CellPoint X) = ⟨k,b,push g t⟩ := by
    have e := congrArg (decode X) (h t.val)
    rwa [decode_ev,decode_ev,norm_epi,norm_epi] at e
  obtain rfl : n = k := congrArg Sigma.fst (H (center m))
  have E (t : InteriorPoint m) : (a,push f t) = (b,push g t) :=
    eq_of_heq (Sigma.mk.inj (H t)).2
  have ab : a = b := congrArg Prod.fst (E (center m))
  have fg : f = g := recover f g fun t => congrArg (fun p => p.2.val) (E t)
  rw [fg,ab]

end Support

theorem unitMono : Specs.JointFoundations.FND08.unitMono.{u} := by
  intro X
  apply (NatTrans.mono_iff_mono_app _).mpr
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).mpr
  intro x y h
  have e := congrArg ULift.down h
  rw [sSetTopAdj_unit_app_app_down,sSetTopAdj_unit_app_app_down] at e
  exact ev_inj x y fun t => ConcreteCategory.congr_hom e (ULift.up t)

end JointFoundations.FND08
