import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealize
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
noncomputable section
open CategoryTheory P202.Cellular Set Topology Convexity Opposite
open scoped Simplicial
universe u
namespace JointTopology.Realization
variable {X Y : SSet.{u}}

lemma chart_natural (f : X ⟶ Y) (n : ℕ) (x : X _⦋n⦌) (t : StandardSimplex n) :
    SSet.toTop.map f (chart X n x t) = chart Y n (f.app _ x) t := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) (op ⦋n⦌)) x
  exact congrArg (fun a => TopCat.toSSetObjEquiv (SSet.toTop.obj Y) (op ⦋n⦌) a t) h.symm

theorem naturalTheorem : naturalSpec.{u} := by
  intro Y g n
  exact ⟨SSet.nonDegenerateEquivOfIso g, fun x => ⟨rfl, chart_natural g.hom n x.val⟩⟩

lemma chart_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : StandardSimplex m) :
    chart X m (X.map f.op x) t = chart X n x (t.map f) := by
  unfold chart
  rw [← TopCat.toSSetObjEquiv_naturality_apply f]
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) x
  change (sSetTopAdj.unit.app X).app _ (X.map f.op x) = (TopCat.toSSet.obj (SSet.toTop.obj X)).map f.op ((sSetTopAdj.unit.app X).app _ x) at h
  rw [h]

variable (X)
abbrev rel := Relation.EqvGen.setoid (Glue X)
abbrev Q := Quotient (rel X)
abbrev q : Pieces X → Q X := Quotient.mk _

def liftQ : X ⟶ TopCat.toSSet.obj (TopCat.of (Q X)) where
  app m := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv _ m).symm
    ⟨fun t => q X ⟨m.unop.len, x, t⟩, continuous_quotient_mk'.comp
      (continuous_sigmaMk.comp continuous_sigmaMk)⟩
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f
    ext x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Glue.map f.unop x t))

def back := (sSetTopAdj.homEquiv X (TopCat.of (Q X))).symm (liftQ X)

lemma back_project (a : Pieces X) : back X (project X a) = q X a := by
  have h := (sSetTopAdj.homEquiv X (TopCat.of (Q X))).apply_symm_apply (liftQ X)
  rw [sSetTopAdj.homEquiv_unit] at h
  exact congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of (Q X)) (op ⦋a.1⦌) z a.2.2)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋a.1⦌)) a.2.1)

lemma project_sound {a b : Pieces X} (h : Relation.EqvGen (Glue X) a b) :
    project X a = project X b := by
  induction h with
  | rel a b h => cases h with | map f x t => exact chart_map (X := X) f x t
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

lemma project_cont : Continuous (project X) :=
  continuous_sigma_iff.mpr fun n => continuous_sigma_iff.mpr fun x => (chart X n x).continuous

def forward : TopCat.of (Q X) ⟶ SSet.toTop.obj X :=
  TopCat.ofHom ⟨Quotient.lift (project X) (fun _ _ h => project_sound X h),
    (isQuotientMap_quotient_mk' (s := rel X)).continuous_iff.mpr (project_cont X)⟩

lemma back_forward : back X ≫ forward X = 𝟙 _ := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_unit, sSetTopAdj.homEquiv_unit]
  ext m x
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  change forward X (back X (project X ⟨m.unop.len, x, t⟩)) = _
  rw [back_project]
  rfl

theorem quotientTheorem : quotientSpec.{u} := by
  intro Y
  refine ⟨?_, fun a b => ⟨fun h => ?_, project_sound Y⟩⟩
  · have hq : IsQuotientMap (q Y) := isQuotientMap_quotient_mk'
    have hf : IsQuotientMap (forward Y) := by
      apply IsQuotientMap.of_comp (back Y).hom.continuous (forward Y).hom.continuous
      rw [show (forward Y) ∘ (back Y) = id from funext fun x => ConcreteCategory.congr_hom (back_forward Y) x]
      exact (Homeomorph.refl _).isQuotientMap
    exact hf.comp hq
  · apply Quotient.exact (s := rel Y)
    change q Y a = q Y b
    rw [← back_project, ← back_project, h]

open P202.Topology.DeltaSupport CategoryTheory.Limits

lemma positive_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f]
    {t : StandardSimplex m} (ht : t ∈ standardSimplexInterior m) :
    t.map f ∈ standardSimplexInterior n := by
  intro i
  obtain ⟨j, rfl⟩ := SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi f) i
  change 0 < (t.weights.mapDomain f) (f j)
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  apply Finset.sum_pos'
  · intro k _
    simp only [Finsupp.single_apply]
    split
    · exact t.nonneg _
    · exact le_rfl
  · exact ⟨j, Finsupp.mem_support_iff.mpr (ht j).ne', by simpa using ht j⟩

variable {X}
abbrev Emb (m n : ℕ) := Fin (m+1) ↪o Fin (n+1)
abbrev face {m n} (a : Emb m n) := SimplexCategory.mkHom a.toOrderHom

def Reduces {n : ℕ} (x : X _⦋n⦌) (t : StandardSimplex n) (r : Interiors X) : Prop :=
  ∃ (m : ℕ) (a : Emb m n) (s : StandardSimplex m) (f : ⦋m⦌ ⟶ ⦋r.1⦌),
    s ∈ standardSimplexInterior m ∧ orderedAffineFace a s = t ∧ Epi f ∧
    X.map (face a).op x = X.map f.op r.2.1.val ∧ s.map f = r.2.2.val

lemma reduces_exists {n : ℕ} (x : X _⦋n⦌) (t : StandardSimplex n) :
    ∃ r, Reduces (X := X) x t r := by
  obtain ⟨m, _, a, s, hs, rfl⟩ := exists_interior_face t
  obtain ⟨k, f, hf, y, hy⟩ := X.exists_nonDegenerate (X.map (face a).op x)
  exact ⟨⟨k, y, ⟨_, positive_map f hs⟩⟩, m, a, s, f, hs, rfl, hf, hy, rfl⟩

lemma reduces_unique {n : ℕ} {x : X _⦋n⦌} {t : StandardSimplex n} {p q : Interiors X}
    (hp : Reduces (X := X) x t p) (hq : Reduces (X := X) x t q) : p = q := by
  rcases p with ⟨i,y,u⟩
  rcases q with ⟨j,z,v⟩
  obtain ⟨m,a,s,f,hs,ha,hf,hy,hu⟩ := hp
  obtain ⟨l,b,w,g,hw,hb,hg,hz,hv⟩ := hq
  obtain ⟨rfl, h, h'⟩ := positive_face_unique a b s w hs hw (ha.trans hb.symm)
  cases h
  cases h'
  obtain rfl := X.unique_nonDegenerate_dim _ f y hy g z hz
  obtain rfl := X.unique_nonDegenerate_map _ f y hy g z hz
  obtain rfl := X.unique_nonDegenerate_simplex _ f y hy f z hz
  have : u = v := Subtype.ext (hu.symm.trans hv)
  subst v
  rfl

lemma factor {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃ (k : ℕ) (e : ⦋m⦌ ⟶ ⦋k⦌) (b : Emb k n), Epi e ∧ e ≫ face b = f := by
  let i := image.ι f
  let b : Emb (Limits.image f).len n := OrderEmbedding.ofStrictMono _ (i.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.mp (inferInstance : Mono (image.ι f))))
  exact ⟨_, factorThruImage f, b, inferInstance, image.fac f⟩

lemma common_reduction {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : StandardSimplex m) :
    ∃ r : Interiors X, Reduces (X := X) (X.map g.op x) t r ∧ Reduces (X := X) x (t.map g) r := by
  obtain ⟨l, _, a, s, hs, rfl⟩ := exists_interior_face t
  obtain ⟨k,e,b,he,h⟩ := factor (face a ≫ g)
  obtain ⟨i, f, hf, y, hy⟩ := X.exists_nonDegenerate (X.map (face b).op x)
  refine ⟨⟨i,y,⟨_, positive_map f (positive_map e hs)⟩⟩,
    ⟨l,a,s,e ≫ f,hs,rfl,inferInstance,?_,?_⟩,
    ⟨k,b,s.map e,f,positive_map e hs,?_,hf,hy,rfl⟩⟩
  · change X.map (face a).op (X.map g.op x) = X.map (e ≫ f).op y.val
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, ← h, op_comp, op_comp,
      X.map_comp, X.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hy]
  · exact (StdSimplex.map_map s e f).symm
  · change (s.map e).map (face b) = (s.map (face a)).map g
    rw [StdSimplex.map_map, StdSimplex.map_map]
    exact congrArg (fun j : ⦋l⦌ ⟶ ⦋n⦌ => s.map j) h

def reduce (a : Pieces X) : Interiors X :=
  (reduces_exists (X := X) a.2.1 a.2.2).choose

lemma reduce_spec (a : Pieces X) : Reduces (X := X) a.2.1 a.2.2 (reduce a) :=
  (reduces_exists (X := X) a.2.1 a.2.2).choose_spec

lemma reduce_eq {a b : Pieces X} (h : project X a = project X b) :
    reduce a = reduce b := by
  replace h := ((quotientTheorem X).2 a b).mp h
  induction h with
  | rel a b h =>
    cases h with
    | map f x t =>
      obtain ⟨r,ha,hb⟩ := common_reduction (X := X) f x t
      exact (reduces_unique (reduce_spec _) ha).trans (reduces_unique hb (reduce_spec (X := X) ⟨_, x, t.map f⟩))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

abbrev raw (a : Interiors X) : Pieces X := ⟨a.1, a.2.1.val, a.2.2.val⟩

lemma reduce_raw (a : Interiors X) : reduce (raw a) = a := by
  apply reduces_unique (reduce_spec _)
  exact ⟨a.1, (OrderIso.refl _).toOrderEmbedding, a.2.2.val, 𝟙 _, a.2.2.property,
    StdSimplex.map_id _, inferInstance, rfl, StdSimplex.map_id _⟩

lemma evaluate_reduce (a : Pieces X) : evaluate X (reduce a) = project X a := by
  obtain ⟨m,b,s,f,hs,hb,hf,hx,ht⟩ := reduce_spec a
  unfold evaluate project
  rw [← ht, ← chart_map, ← hx, chart_map]
  exact congrArg (chart X _ _) hb

theorem interiorTheorem : interiorSpec.{u} := by
  intro Y
  constructor
  · intro a b h
    exact (reduce_raw a).symm.trans ((reduce_eq (a := raw a) (b := raw b) h).trans (reduce_raw b))
  · intro y
    obtain ⟨a,rfl⟩ := (quotientTheorem Y).1.surjective y
    exact ⟨_, evaluate_reduce a⟩

open P202.Topology.DeltaBoundary
variable (X)

def coord : |X| ≃ Interiors X := (Equiv.ofBijective _ (interiorTheorem X)).symm

@[simp] lemma coord_eval (a : Interiors X) : coord X (evaluate X a) = a :=
  (coord X).apply_symm_apply a

lemma eval_coord (y : |X|) : evaluate X (coord X y) = y :=
  (coord X).symm_apply_apply y

lemma dim_chart (n : ℕ) (x : X _⦋n⦌) (t : StandardSimplex n) :
    (coord X (chart X n x t)).1 ≤ n := by
  obtain ⟨m,hm,a,s,hs,rfl⟩ := exists_interior_face t
  obtain ⟨k,f,hf,y,hy⟩ := X.exists_nonDegenerate (X.map (face a).op x)
  have h : chart X n x (orderedAffineFace a s) =
      evaluate X ⟨k,y,⟨_, positive_map f hs⟩⟩ := by
    change chart X n x (s.map (face a)) = chart X k y.val (s.map f)
    rw [← chart_map, hy, chart_map]
  rw [h, coord_eval]
  exact (SimplexCategory.le_of_epi f).trans hm

lemma dim_boundary (n : ℕ) (x : X _⦋n⦌) (t : StandardSimplex n) (ht : t ∈ Boundary n) :
    (coord X (chart X n x t)).1 < n := by
  obtain ⟨⟨m,a,s⟩,h⟩ := faceProjection_surjective n ⟨t,ht⟩
  have h' : s.map (face a) = t := congrArg Subtype.val h
  rw [← h', ← chart_map]
  exact lt_of_le_of_lt (dim_chart X _ _ _) m.2

lemma chart_factor (n : ℕ) (x : X _⦋n⦌) :
    ∃ (m : ℕ) (_ : m ≤ n) (y : X.nonDegenerate m) (g : C(StandardSimplex n, StandardSimplex m)),
      ∀ t, chart X n x t = chart X m y.val (g t) := by
  obtain ⟨m,f,hf,y,rfl⟩ := X.exists_nonDegenerate x
  exact ⟨m, SimplexCategory.le_of_epi f, y,
    ⟨_, StdSimplex.continuous_map ℝ f⟩, chart_map f y.val⟩

lemma closed_test (U : Set |X|) :
    IsClosed U ↔ ∀ n (x : X.nonDegenerate n), IsClosed (chart X n x.val ⁻¹' U) := by
  refine ⟨fun h n x => h.preimage (chart X n x.val).continuous, fun h => ?_⟩
  apply (quotientTheorem X).1.isCoinducing.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro n
  apply isClosed_sigma_iff.mpr
  intro x
  change IsClosed (chart X n x ⁻¹' U)
  obtain ⟨m,_,y,g,hg⟩ := chart_factor X n x
  rw [show ⇑(chart X n x) = chart X m y.val ∘ g from funext hg]
  exact (h m y).preimage g.continuous

def Good (n : ℕ) (F : |X| → ℝ) : Prop :=
  ∀ m < n, ∀ x : X.nonDegenerate m, Continuous (F ∘ chart X m x.val)

lemma extend_chart {n : ℕ} {F : |X| → ℝ} (h : Good X n F) (x : X.nonDegenerate n) :
    ∃ g : C(StandardSimplex n, ℝ), ∀ t ∈ Boundary n, g t = F (chart X n x.val t) := by
  let f : C(ProperFaceSum n, ℝ) := ⟨fun p => F (chart X n x.val (faceProjection n p).val), by
    apply continuous_sigma
    intro m
    apply continuous_sigma
    intro a
    change Continuous (fun s : StandardSimplex m.val => F (chart X n x.val (s.map (face a))))
    simp_rw [← chart_map]
    obtain ⟨l,hl,y,g,hg⟩ := chart_factor X m.val (X.map (face a).op x.val)
    simp_rw [hg]
    exact (h l (lt_of_le_of_lt hl m.2) y).comp g.continuous⟩
  obtain ⟨g,hg⟩ := exists_boundary_extension n f (fun p q he =>
    congrArg (fun z : Boundary n => F (chart X n x.val z.val)) he)
  refine ⟨g, fun t ht => ?_⟩
  obtain ⟨p,hp⟩ := faceProjection_surjective n ⟨t,ht⟩
  exact (congrArg g (congrArg Subtype.val hp)).symm.trans ((hg p).trans
    (congrArg (fun z : Boundary n => F (chart X n x.val z.val)) hp))

lemma install {n : ℕ} {F : |X| → ℝ} (h : Good X n F)
    (g : X.nonDegenerate n → C(StandardSimplex n, ℝ))
    (hg : ∀ x t, t ∈ Boundary n → g x t = F (chart X n x.val t)) :
    ∃ G, Good X (n+1) G ∧ (∀ y, (coord X y).1 < n → G y = F y) ∧
      ∀ x t, G (chart X n x.val t) = g x t := by
  let val : Interiors X → ℝ := fun ⟨m,x,t⟩ =>
    if e : m = n then (e ▸ g : X.nonDegenerate m → C(StandardSimplex m, ℝ)) x t.val
    else F (chart X m x.val t.val)
  let G := val ∘ coord X
  have low (y) (hy : (coord X y).1 < n) : G y = F y := by
    change val (coord X y) = _
    simp only [val, dite_eq_right hy.ne]
    exact congrArg F (eval_coord X y)
  have top (x : X.nonDegenerate n) (t) : G (chart X n x.val t) = g x t := by
    by_cases ht : t ∈ standardSimplexInterior n
    · change val (coord X (evaluate X ⟨n,x,⟨t,ht⟩⟩)) = _
      rw [coord_eval]
      simp [val]
    · exact (low _ (dim_boundary X n _ t ht)).trans (hg x t ht).symm
  refine ⟨G, ?_,low,top⟩
  intro m hm x
  rcases Nat.lt_succ_iff.mp hm |>.eq_or_lt with rfl|hl
  · rw [show G ∘ chart X m x.val = ⇑(g x) from funext (top x)]
    exact (g x).continuous
  · rw [show G ∘ chart X m x.val = F ∘ chart X m x.val from
      funext fun t => low _ (lt_of_le_of_lt (dim_chart X m _ t) hl)]
    exact h m hl x

lemma step (n) (F : {f // Good X n f}) :
    ∃ G : {f // Good X (n+1) f}, ∀ y, (coord X y).1 < n → G.val y = F.val y := by
  choose g hg using extend_chart X F.property
  obtain ⟨G,hG,h,_⟩ := install X F.property g hg
  exact ⟨⟨G,hG⟩,h⟩

lemma extend_good {n} {F} (h : Good X n F) :
    ∃ G : C(|X|, ℝ), ∀ y, (coord X y).1 < n → G y = F y := by
  let A : ∀ i : ℕ, {f // Good X (n+i) f} :=
    Nat.rec ⟨F,h⟩ fun i f => (step X (n+i) f).choose
  have stable (y) (i j : ℕ) (hij : i ≤ j) (hy : (coord X y).1 < n+i) :
      (A j).val y = (A i).val y := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((step X (n+j) (A j)).choose_spec y (by omega)).trans ih
  let G (y) := (A ((coord X y).1+1)).val y
  refine ⟨⟨G, continuous_iff_isClosed.mpr ?_⟩, fun y hy => stable y 0 ((coord X y).1+1) (Nat.zero_le _) hy⟩
  intro B hB
  apply (closed_test X _).mpr
  intro m x
  have he : G ∘ chart X m x.val = (A (m+1)).val ∘ chart X m x.val := by
    funext t
    exact (stable _ _ _ (Nat.succ_le_succ (dim_chart X m x.val t)) (by omega)).symm
  rw [← preimage_comp, he]
  exact hB.preimage ((A (m+1)).property m (by omega) x)

lemma chart_inj (n) (x : X.nonDegenerate n) :
    InjOn (chart X n x.val) (standardSimplexInterior n) := by
  intro t ht u hu e
  have he : (⟨n,x,⟨t,ht⟩⟩ : Interiors X) = ⟨n,x,⟨u,hu⟩⟩ :=
    (interiorTheorem X).1 e
  simpa using he

lemma separate (a b : Interiors X) (hne : evaluate X a ≠ evaluate X b) (hle : b.1 ≤ a.1) :
    ∃ F : C(|X|, ℝ), F (evaluate X a) ≠ F (evaluate X b) := by
  classical
  rcases a with ⟨n,x,t⟩
  let y := evaluate X b
  let S := {u | u ∈ standardSimplexInterior n ∧ chart X n x.val u = y}
  have hS : S.Subsingleton := fun _ hu _ hv =>
    chart_inj X n x hu.1 hv.1 (hu.2.trans hv.2.symm)
  have : T2Space (StandardSimplex n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  obtain ⟨g,hg,hbd,hs⟩ := exists_simplex_bump n t.val t.property S hS.isClosed
    (fun h => hne h.2)
  let G (c : X.nonDegenerate n) := if c = x then g else 0
  have h0 : Good X n (fun _ => 0) := fun _ _ _ => continuous_const
  obtain ⟨f,hf,hl,ht⟩ := install X h0 G (by
    intro c u hu
    unfold G
    split
    · exact hbd u hu
    · rfl)
  obtain ⟨F,hF⟩ := extend_good X hf
  have hy : f y = 0 := by
    rcases lt_or_eq_of_le (show b.1 ≤ n from hle) with h|h
    · exact hl y (by unfold y; rw [coord_eval]; exact h)
    rcases b with ⟨m,c,u⟩
    change m = n at h
    subst m
    change f (chart X n c.val u.val) = 0
    rw [ht]
    by_cases hc : c = x
    · subst c
      simpa [G] using hs u.val ⟨u.property,rfl⟩
    · simp [G,hc]
  refine ⟨F, ?_⟩
  rw [hF _ (by rw [coord_eval]; exact Nat.lt_succ_self _),
      hF _ (by rw [coord_eval]; exact Nat.lt_succ_of_le hle), hy]
  change f (chart X n x.val t.val) ≠ 0
  rw [ht]
  simp [G,hg]

lemma hausdorff : T2Space |X| := by
  apply P202.Topology.t2Space_of_continuous_scalar_separation
  intro x y h
  obtain ⟨a,rfl⟩ := (interiorTheorem X).2 x
  obtain ⟨b,rfl⟩ := (interiorTheorem X).2 y
  rcases le_total b.1 a.1 with h'|h'
  · exact separate X a b h h'
  · obtain ⟨F,hF⟩ := separate X b a h.symm h'
    exact ⟨F,hF.symm⟩

lemma chart_emb (n) (x : X.nonDegenerate n) :
    IsEmbedding ((standardSimplexInterior n).domRestrict (chart X n x.val)) := by
  have := hausdorff X
  apply P202.Topology.isEmbedding_restrict_of_isClosedMap _ (chart X n x.val).continuous
    (chart X n x.val).continuous.isClosedMap _ _ (chart_inj X n x)
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro t ⟨s,hs,he⟩
  by_contra ht
  have hd := dim_boundary X n x.val t ht
  rw [← he] at hd
  change (coord X (evaluate X ⟨n,x,⟨s,hs⟩⟩)).1 < n at hd
  rw [coord_eval] at hd
  exact Nat.lt_irrefl n hd

lemma finite_cover (n : ℕ) (x : X _⦋n⦌) :
    ∃ F : Finset (Σ m, X.nonDegenerate m), range (chart X n x) ⊆
      ⋃ d ∈ F, chart X d.1 d.2.val '' standardSimplexInterior d.1 := by
  classical
  let Faces := Σ m : Fin (n+1), Emb m.val n
  have : Fintype Faces := Fintype.ofFinite _
  have h (p : Faces) : ∃ d : Σ m, X.nonDegenerate m,
      ∀ t ∈ standardSimplexInterior p.1.val,
        chart X n x (orderedAffineFace p.2 t) ∈
          chart X d.1 d.2.val '' standardSimplexInterior d.1 := by
    obtain ⟨k,f,hf,y,hy⟩ := X.exists_nonDegenerate (X.map (face p.2).op x)
    refine ⟨⟨k,y⟩,fun t ht => ⟨_,positive_map f ht,?_⟩⟩
    change chart X k y.val (t.map f) = chart X n x (t.map (face p.2))
    rw [← chart_map, ← hy, chart_map]
  choose d hd using h
  refine ⟨Finset.univ.image d, ?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨m,hm,a,u,hu,rfl⟩ := exists_interior_face t
  let p : Faces := ⟨⟨m,Nat.lt_succ_of_le hm⟩,a⟩
  exact mem_iUnion₂.mpr ⟨d p, Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩, hd p u hu⟩

variable {X} (A : X.Subcomplex)

def push (a : Interiors A.toSSet) : Interiors X :=
  ⟨a.1, ⟨A.ι.app _ a.2.1.val,
    (SSet.nonDegenerate_iff_of_mono A.ι _).mpr a.2.1.property⟩, a.2.2⟩

lemma push_injective : Function.Injective (push A) := by
  rintro ⟨m,x,t⟩ ⟨n,y,u⟩ h
  obtain rfl : m = n := congrArg Sigma.fst h
  have hh := (Sigma.mk.inj h).2
  have he : (push A ⟨m,x,t⟩).2 = (push A ⟨m,y,u⟩).2 := eq_of_heq hh
  have hxy : x = y := Subtype.ext (Subtype.ext (congrArg (fun p => p.1.val) he))
  have htu : t = u := congrArg Prod.snd he
  subst y u
  rfl

lemma coord_push (z : |A.toSSet|) :
    coord X (SSet.toTop.map A.ι z) = push A (coord A.toSSet z) := by
  obtain ⟨a,rfl⟩ := (interiorTheorem A.toSSet).2 z
  rw [coord_eval]
  unfold evaluate
  rw [chart_natural]
  exact coord_eval X (push A a)

lemma inclusion_injective : Function.Injective (SSet.toTop.map A.ι) := by
  intro z w h
  apply (coord A.toSSet).injective
  apply push_injective A
  rw [← coord_push, ← coord_push, h]

lemma selected (y : |X|) :
    y ∈ range (SSet.toTop.map A.ι) ↔ (coord X y).2.1.val ∈ A.obj _ := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [coord_push]
    exact (coord A.toSSet z).2.1.val.property
  · obtain ⟨⟨n,x,t⟩,rfl⟩ := (interiorTheorem X).2 y
    rw [coord_eval]
    intro hx
    let z : A.toSSet _⦋n⦌ := ⟨x.val,hx⟩
    exact ⟨_,chart_natural A.ι n z t.val⟩

lemma inclusion_closed : IsClosedEmbedding (SSet.toTop.map A.ι) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (SSet.toTop.map A.ι).hom.continuous (inclusion_injective A)
  intro U hU
  let B := SSet.toTop.map A.ι '' U
  apply (closed_test X B).mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    by_cases hx : x.val ∈ A.obj _
    · let z : A.toSSet _⦋n⦌ := ⟨x.val,hx⟩
      have he : chart X n x.val ⁻¹' B = chart A.toSSet n z ⁻¹' U := by
        ext t
        change chart X n (A.ι.app _ z) t ∈ B ↔ _
        rw [← chart_natural]
        exact (inclusion_injective A).mem_set_image
      rw [he]
      exact hU.preimage (chart A.toSSet n z).continuous
    let V := chart X n x.val ⁻¹' B
    have hv : V ⊆ Boundary n := by
      intro t ht hp
      have hr : evaluate X ⟨n,x,⟨t,hp⟩⟩ ∈ range (SSet.toTop.map A.ι) :=
        image_subset_range _ _ ht
      rw [selected, coord_eval] at hr
      exact hx hr
    have hv' : IsClosed ((Subtype.val : Boundary n → _) ⁻¹' V) := by
      apply (quotient_faceProjection n).isCoinducing.isClosed_preimage.mp
      apply isClosed_sigma_iff.mpr
      intro m
      apply isClosed_sigma_iff.mpr
      intro a
      obtain ⟨l,hl,y,g,hg⟩ := chart_factor X m.val (X.map (face a).op x.val)
      have he : (fun t : StandardSimplex m.val => chart X n x.val (t.map (face a))) =
          chart X l y.val ∘ g := by
        funext t
        rw [← chart_map]
        exact hg t
      change IsClosed ((fun t : StandardSimplex m.val => chart X n x.val (t.map (face a))) ⁻¹' B)
      rw [he]
      exact (ih l (lt_of_le_of_lt hl m.2) y).preimage g.continuous
    have H := (isClosed_boundary n).isClosedEmbedding_subtypeVal.isClosedMap _ hv'
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hv] at H

variable (X) (e : ∀ n, Disk n ≃ₜ StandardSimplex n)
  (he : ∀ n (t : Disk n), e n t ∈ standardSimplexInterior n ↔ ‖t.val‖ < 1)

@[instance_reducible] def cells : CellStructure |X| where
  Cell := fun n => X.nonDegenerate n
  characteristic n c := (chart X n c.val).comp ⟨e n, (e n).continuous⟩

include he in
lemma open_description (n) (c : X.nonDegenerate n) :
    letI := cells X e
    openCell |X| n c = chart X n c.val '' standardSimplexInterior n := by
  let := cells X e
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨e n (interiorInclusion n z), (he n _).mpr (by
      change ‖z.val‖ < 1
      simpa only [Metric.mem_ball, dist_zero_right] using z.property), rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have hz := (he n ((e n).symm t)).mp (by simpa)
    refine ⟨⟨((e n).symm t).val, by simpa only [Metric.mem_ball, dist_zero_right] using hz⟩,?_⟩
    exact congrArg (chart X n c.val) ((e n).apply_symm_apply t)

lemma subcomplex_aux [CWStructure |X|]
    (idx : ∀ n, Cell |X| n ≃ X.nonDegenerate n)
    (ho : ∀ n c, openCell |X| n c = chart X n (idx n c).val '' standardSimplexInterior n)
    (A : X.Subcomplex) :
    ∃ B : Subcomplex |X|, B.carrier = range (SSet.toTop.map A.ι) ∧
      ∀ n c, c ∈ B.cells n ↔ (idx n c).val ∈ A.obj _ := by
  let S (n) : Set (Cell |X| n) := {c | (idx n c).val ∈ A.obj _}
  have h (n) (c : S n) : openCell |X| n c.val ⊆ range (SSet.toTop.map A.ι) := by
    rw [ho]
    rintro _ ⟨t,ht,rfl⟩
    change evaluate X ⟨n,idx n c.val,⟨t,ht⟩⟩ ∈ _
    rw [selected, coord_eval]
    exact c.property
  have H : (⋃ n, ⋃ c : S n, openCell |X| n c.val) = range (SSet.toTop.map A.ι) := by
    refine Subset.antisymm (iUnion₂_subset h) ?_
    intro y hy
    obtain ⟨⟨n,x,t⟩,rfl⟩ := (interiorTheorem X).2 y
    rw [selected, coord_eval] at hy
    obtain ⟨c,rfl⟩ := (idx n).surjective x
    refine mem_iUnion₂.mpr ⟨n,⟨c,hy⟩,?_⟩
    rw [ho]
    exact ⟨t.val,t.property,rfl⟩
  refine ⟨⟨S,?_⟩, H, fun _ _ => Iff.rfl⟩
  intro n c hc
  rw [H]
  exact closure_minimal (h n ⟨c,hc⟩) (inclusion_closed A).isClosed_range

set_option maxHeartbeats 800000 in
theorem cwTheorem : cwSpec.{u} := by
  choose e he using P202.Topology.diskSimplexParametrization
  refine ⟨e,he,?_⟩
  intro Y
  have := hausdorff Y
  let := cells Y e
  have ho := open_description Y e he
  have hi (n) (c : Cell |Y| n) : IsEmbedding (interiorMap |Y| n c) := by
    let k : OpenDisk n → standardSimplexInterior n := fun x =>
      ⟨e n (interiorInclusion n x), (he n _).mpr (by
        change ‖x.val‖ < 1
        simpa only [Metric.mem_ball, dist_zero_right] using x.property)⟩
    have hk : IsEmbedding k := ((e n).isEmbedding.comp
      (.inclusion (Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)))).codRestrict _ _
    exact (chart_emb Y n c).comp hk
  have hd : (univ : Set (Σ n, Cell |Y| n)).PairwiseDisjoint
      (fun d => openCell |Y| d.1 d.2) := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    change ∀ ⦃y⦄, y ∈ openCell |Y| a.1 a.2 → y ∉ openCell |Y| b.1 b.2
    rw [ho,ho]
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,h⟩
    have eq : (⟨b.1,b.2,⟨s,hs⟩⟩ : Interiors Y) = ⟨a.1,a.2,⟨t,ht⟩⟩ :=
      (interiorTheorem Y).1 h
    exact hab (congrArg (fun r : Interiors Y => (⟨r.1,r.2.1⟩ : Σ n, Cell |Y| n)) eq.symm)
  have hc : ⋃ n, ⋃ c : Cell |Y| n, openCell |Y| n c = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨⟨n,x,t⟩,rfl⟩ := (interiorTheorem Y).2 y
    exact mem_iUnion₂.mpr ⟨n,x, by rw [ho]; exact ⟨t.val,t.property,rfl⟩⟩
  have hb (n) (c : Cell |Y| n) :
      MapsTo (boundaryMap |Y| n c) univ (skeletonLT |Y| n) := by
    intro x _
    let t := e n (boundaryInclusion n x)
    have ht : t ∈ Boundary n := by
      intro h
      have hl : ‖x.val‖ < 1 := (he n (boundaryInclusion n x)).mp h
      exact hl.ne (by simpa only [Metric.mem_sphere, dist_zero_right] using x.property)
    let z := chart Y n (show Y.nonDegenerate n from c).val t
    let a := coord Y z
    refine mem_iUnion.mpr ⟨a.1,mem_iUnion.mpr ⟨dim_boundary Y n (show Y.nonDegenerate n from c).val t ht,
      mem_iUnion.mpr ⟨a.2.1,?_⟩⟩⟩
    rw [ho]
    exact ⟨a.2.2.val,a.2.2.property,eval_coord Y z⟩
  have hf (n) (c : Cell |Y| n) : ∃ F : Finset (Σ m, Cell |Y| m),
      closedCell |Y| n c ⊆ ⋃ d ∈ F, openCell |Y| d.1 d.2 := by
    obtain ⟨F,hF⟩ := finite_cover Y n (show Y.nonDegenerate n from c).val
    refine ⟨F,?_⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨d,hd,ht⟩ := mem_iUnion₂.mp (hF ⟨e n t,rfl⟩)
    exact mem_iUnion₂.mpr ⟨d,hd,by rw [ho]; exact ht⟩
  have hw (B : Set |Y|) : IsClosed B ↔
      ∀ n (c : Cell |Y| n), IsClosed (characteristic |Y| n c ⁻¹' B) := by
    refine ⟨fun h n c => h.preimage (characteristic |Y| n c).continuous, fun h =>
      (closed_test Y B).mpr fun n c => ?_⟩
    exact (e n).isQuotientMap.isCoinducing.isClosed_preimage.mp (h n c)
  let C := P202.Topology.cwStructureOfWeak hi hd hc hb hf hw
  refine ⟨C,fun _ => Equiv.refl _,fun _ _ _ => rfl,fun A => ⟨inclusion_closed A,?_⟩⟩
  let := C
  exact subcomplex_aux Y (fun _ => Equiv.refl _) ho A

end JointTopology.Realization
