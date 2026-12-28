import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryImmersion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFlowProduct

namespace JointTopology.Whitney.BoxFlow
open SmoothManifolds
open scoped ContDiff
noncomputable section
universe u v w r s
variable {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P]
  {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N]
  {R : Manifold m l N} {Y : Set N} {κ : Type s}
  {T : Manifold q b P} {p : P} {U : Set P}

open Filter Topology
variable {B : Box T p U} {D : Stratification S X ι} {f : X → P}
  (F : Flows B D f)

def slot (B : Box T p U) (j : Fin q) (a : U) (x : OverSet f U) : Times B f j :=
  ⟨(x, coord B a j - coord B (base x) j), by
    change coord B (base x) j + (coord B a j - coord B (base x) j) ∈ B.I j
    rw [add_sub_cancel]
    have h : (B.c a.val).val ∈ (fun y => (B.c y).val) '' U := ⟨_,a.property,rfl⟩
    rw [B.rect] at h
    exact h j⟩

def step (j : Fin q) (a : U) (x : OverSet f U) := F.act j (slot B j a x)

lemma step_coord (j : Fin q) (a : U) (x : OverSet f U) (i : Fin q) :
    coord B (base (step F j a x)) i =
      if i = j then coord B a j else coord B (base x) i := by
  rw [step, F.translate]
  simp only [slot, add_sub_cancel]

def run (L : List (Fin q)) (a : U) (x : OverSet f U) :=
  L.foldl (fun y j => step F j a y) x

lemma run_coord (L : List (Fin q)) (a : U) (x : OverSet f U) (i : Fin q) :
    coord B (base (run F L a x)) i =
      if i ∈ L then coord B a i else coord B (base x) i := by
  induction L generalizing x with
  | nil => simp [run]
  | cons j L ih =>
    change coord B (base (run F L a (step F j a x))) i = _
    rw [ih, step_coord]
    by_cases h : i = j
    · subst i; simp
    · simp [h]

lemma cancel (L : List (Fin q)) (h : L.Nodup) (a b : U) (x : OverSet f U)
    (hx : ∀ i ∈ L, coord B (base x) i = coord B b i) :
    run F L.reverse b (run F L a x) = x := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    rw [List.reverse_cons]
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp h
    have h' := ih hl (step F j a x) (by
      intro i hi
      rw [step_coord, ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))]
      exact hx i (List.mem_cons_of_mem _ hi))
    unfold run at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons, h']
    apply F.undo j (slot B j a x) (slot B j b (step F j a x)) rfl
    change coord B b j - coord B (base (step F j a x)) j = -(coord B a j - coord B (base x) j)
    rw [step_coord, ite_eq_left rfl, hx j (by simp), neg_sub]

def order (q : ℕ) := List.finRange q

lemma dest (a : U) (x : OverSet f U) (L : List (Fin q)) (h : ∀ i, i ∈ L) :
    f (run F L a x).val = a.val := by
  apply B.c.injOn (B.sub (run F L a x).property) (B.sub a.property)
  apply Subtype.ext
  funext i
  exact (run_coord F L a x i).trans (ite_eq_left (h i))

lemma run_cont {Z : Type*} [TopologicalSpace Z] (L : List (Fin q))
    {a : Z → U} {x : Z → OverSet f U} (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun z => run F L (a z) (x z)) := by
  induction L generalizing x with
  | nil => exact hx
  | cons j L ih =>
    have hc : Continuous (fun t : U => coord B t j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp
        (B.c.continuousOn.comp_continuous continuous_subtype_val (fun t => B.sub t.property)))
    have hb : Continuous (fun z => base (x z)) :=
      (F.family.2.1.comp hx.subtype_val).subtype_mk _
    exact ih (x := fun z => step F j (a z) (x z))
      ((F.cont j).comp ((hx.prodMk ((hc.comp ha).sub (hc.comp hb))).subtype_mk _))

def start (B : Box T p U) (x : FiberAt f p) : OverSet f U :=
  ⟨x.val, x.property.symm ▸ B.center⟩

def homeo : ProductHomeo f p U where
  toFun z := run F (order q) z.2 (start B z.1)
  invFun y := (⟨(run F (order q).reverse ⟨p,B.center⟩ y).val,
    dest F ⟨p,B.center⟩ y _ (by simp [order])⟩,base y)
  left_inv z := by
    have h : base (run F (order q) z.2 (start B z.1)) = z.2 :=
      Subtype.ext (dest F _ _ _ (by simp [order]))
    refine Prod.ext (Subtype.ext ?_) h
    exact congrArg (fun t : OverSet f U => t.val) (cancel F (order q) (List.nodup_finRange _) z.2
      ⟨p,B.center⟩ (start B z.1) (by
        intro i _
        have e : base (start B z.1) = (⟨p,B.center⟩ : U) := Subtype.ext z.1.property
        rw [e]))
  right_inv y := by
    have h := cancel F (order q).reverse (List.nodup_reverse.mpr (List.nodup_finRange q))
      ⟨p,B.center⟩ (base y) y (fun _ _ => rfl)
    rw [List.reverse_reverse] at h
    exact h
  continuous_toFun := run_cont F _ continuous_snd (continuous_fst.subtype_val.subtype_mk _)
  continuous_invFun := ((run_cont F _ continuous_const continuous_id).subtype_val.subtype_mk _).prodMk
    ((F.family.2.1.comp continuous_subtype_val).subtype_mk _)

lemma preserve (L : List (Fin q)) (a : U) (x : OverSet f U) (i : ι)
    (hx : x.val.val ∈ (D.piece i).carrier) :
    (run F L a x).val.val ∈ (D.piece i).carrier := by
  induction L generalizing x with
  | nil => exact hx
  | cons j L ih => exact ih _ (F.stays j (slot B j a x) i hx)

section
variable {Z : Type*} [TopologicalSpace Z]
  {A C H : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Z → A} {g : Z → C} {h : Z → H} {z : Z}

def Germ (s : Z → A) (g : Z → C) (z : Z) : Prop :=
  ∃ V : Set A, IsOpen V ∧ s z ∈ V ∧ ∃ G : A → C, ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
    (fun y => G (s y)) =ᶠ[𝓝 z] g

lemma Germ.pair (hg : Germ s g z) (hh : Germ s h z) :
    Germ s (fun t => (g t,h t)) z := by
  obtain ⟨V,o,v,G,d,e⟩ := hg
  obtain ⟨W,o',w,H',d',e'⟩ := hh
  refine ⟨V ∩ W,o.inter o',⟨v,w⟩,fun t => (G t,H' t),
    (d.mono Set.inter_subset_left).prodMk (d'.mono Set.inter_subset_right),?_⟩
  filter_upwards [e,e'] with t ht ht' using Prod.ext ht ht'

lemma Germ.comp (hh : Germ g h z) (hg : Germ s g z) : Germ s h z := by
  obtain ⟨V,o,v,G,d,e⟩ := hg
  obtain ⟨W,o',w,H',d',e'⟩ := hh
  refine ⟨V ∩ G ⁻¹' W,d.continuousOn.isOpen_inter_preimage o o',⟨v,?_⟩,H' ∘ G,
    d'.comp (d.mono Set.inter_subset_left) (fun _ ht => ht.2),(e.fun_comp H').trans e'⟩
  change G (s z) ∈ W
  exact e.eq_of_nhds.symm ▸ w

lemma Germ.post (hg : Germ s g z) (K : C → H) (d : ContDiff ℝ (⊤ : ℕ∞) K) :
    Germ s (fun y => K (g y)) z :=
  Germ.comp (g := g) ⟨Set.univ,isOpen_univ,Set.mem_univ _,K,d.contDiffOn,
    Eventually.of_forall (fun _ => rfl)⟩ hg

lemma Germ.pull {W : Type*} [TopologicalSpace W] {a : W → Z} {w : W}
    (hg : Germ s g (a w)) (ha : Continuous a) : Germ (s ∘ a) (g ∘ a) w := by
  obtain ⟨V,o,v,G,d,e⟩ := hg
  exact ⟨V,o,v,G,d,e.comp_tendsto (ha.tendsto w)⟩

lemma same (s : Z → A) (z : Z) : Germ s s z :=
  ⟨Set.univ,isOpen_univ,Set.mem_univ _,id,contDiffOn_id,Eventually.of_forall (fun _ => rfl)⟩
end

open SmoothManifolds.FiniteRegularityData

/-- Recover intrinsic coordinates locally from the ambient chart by
straightening the embedding in Euclidean coordinates. -/
lemma recover (A : Stratum S) (x : A.carrier)
    (c : ModelChart n k M) (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    (e : ModelChart A.dim A.kind A.carrier) (he : e ∈ A.smooth.smoothStructure.val)
    (xe : x ∈ e.source) :
    Germ (fun y : A.carrier => (c y.val).val) (fun y => (e y).val) x := by
  have hf := A.embedded
  obtain ⟨V,o,v,G,d,h⟩ := (hf.1 x).2 e he c hc xe hx
  have der := ((d.contDiffAt (o.mem_nhds v)).differentiableAt
    (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)).hasFDerivAt
  have eq : chartDerivative e c Subtype.val x = fderiv ℝ G (e x).val :=
    FiniteRegularity.coordinateDerivative_eq e _ x xe _ ⟨G,der,h⟩
  have hf1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) hf.1
  have inj : Function.Injective (fderiv ℝ G (e x).val) := by
    rw [← eq]
    exact ((MapClasses.chart_invariants A.smooth S Subtype.val hf1 x e c he hc xe hx).2.1).mp
      (hf.2.2.1 x)
  obtain ⟨_,H,dH,_,O,oO,vO,form⟩ := BoundaryImmersion.euclidean_immersion
    (⊤ : ℕ∞) (by simp) G V o d _ v _ der inj
  refine ⟨H.source,H.open_source,?_,fun t => (H t).1,contDiff_fst.comp_contDiffOn dH,?_⟩
  · change (c x.val).val ∈ H.source
    exact h.eq_of_nhds ▸ (form _ vO).1
  · have hec : ContinuousAt (fun y => (e y).val) x :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt xe)
    filter_upwards [hec.preimage_mem_nhds (oO.mem_nhds vO),h] with y hy hy'
    exact (congrArg (fun t => (H t).1) hy').symm.trans (congrArg Prod.fst (form _ hy).2)

variable {Z : Type*} [TopologicalSpace Z] {A : Type} [NormedAddCommGroup A]
  [NormedSpace ℝ A] {s : Z → A} {z : Z}

def InCharts (S : Manifold n k M) (s : Z → A) (x : Z → M) (z : Z) : Prop :=
  ∀ c ∈ S.smoothStructure.val, x z ∈ c.source → Germ s (fun y => (c (x y)).val) z

lemma change_chart {x : Z → M} (h : Continuous x)
    {c : ModelChart n k M} (hc : c ∈ S.smoothStructure.val)
    (hx : x z ∈ c.source) (g : Germ s (fun y => (c (x y)).val) z) :
    InCharts S s x z := by
  intro d hd hd'
  have tr : Germ (fun y => (c y).val) (fun y => (d y).val) (x z) :=
    (manifoldContDiff_id _ _ S.smoothStructure.property.1 (x z)).2 c hc d hd hx hd'
  exact (tr.pull h).comp g

include F in
lemma project_base (i : ι) {x : Z → OverSet f U} (h : Continuous x)
    (mem : ∀ t, (x t).val.val ∈ (D.piece i).carrier)
    (g : InCharts S s (fun t => (x t).val.val) z) :
    InCharts T s (fun t => f (x t).val) z := by
  intro d hd hd'
  let y : Z → (D.piece i).carrier := fun t => ⟨(x t).val.val,mem t⟩
  have cy : Continuous y := h.subtype_val.subtype_val.subtype_mk _
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (x z).val.val
  obtain ⟨e,he,hy⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (y z)
  have hg : Germ (fun a => (e a).val) (fun a => (d (f (pieceIncl D i a))).val) (y z) :=
    ((F.family.2.2 i).1 (y z)).2 e he d hd hy hd'
  exact (hg.pull cy).comp (((recover _ _ c hc hx e he hy).pull cy).comp (g c hc hx))

lemma run_smooth (i : ι) (L : List (Fin q)) {a : Z → U} {x : Z → OverSet f U}
    (ha : Continuous a) (hx : Continuous x)
    (mem : ∀ t, (x t).val.val ∈ (D.piece i).carrier)
    (ga : Germ s (fun t => (B.c (a t).val).val) z)
    (gx : InCharts S s (fun t => (x t).val.val) z) :
    InCharts S s (fun t => (run F L (a t) (x t)).val.val) z := by
  induction L generalizing x with
  | nil => exact gx
  | cons j L ih =>
    let y : Z → {w : Times B f j // w.val.1.val.val ∈ (D.piece i).carrier} :=
      fun t => ⟨slot B j (a t) (x t),mem t⟩
    have hc : Continuous (fun t : U => coord B t j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp
        (B.c.continuousOn.comp_continuous continuous_subtype_val (fun t => B.sub t.property)))
    have hb : Continuous (fun t => base (x t)) :=
      (F.family.2.1.comp hx.subtype_val).subtype_mk _
    have cy : Continuous y :=
      ((hx.prodMk ((hc.comp ha).sub (hc.comp hb))).subtype_mk _).subtype_mk _
    apply ih (x := fun t => step F j (a t) (x t)) ((F.cont j).comp cy.subtype_val)
      (fun t => F.stays j _ i (mem t))
    intro d hd hd'
    obtain ⟨c,hc',hx'⟩ := S.smoothStructure.property.1.1 (x z).val.val
    have gb := project_base F i hx mem gx B.c B.chart (B.sub (x z).property)
    have time : Germ s (fun t => coord B (a t) j - coord B (base (x t)) j) z :=
      ((ga.post (fun v => v j) (contDiff_apply ℝ _ j)).pair
        (gb.post (fun v => v j) (contDiff_apply ℝ _ j))).post
          (fun v => v.1 - v.2) (contDiff_fst.sub contDiff_snd)
    have flow := F.smooth j i (y z) c hc' d hd hx' hd'
    change Germ (fun w : {w : Times B f j // w.val.1.val.val ∈ (D.piece i).carrier} =>
      ((c w.val.val.1.val.val).val,w.val.val.2)) (fun w => (d (F.act j w.val).val.val).val) (y z) at flow
    exact (flow.pull cy).comp ((gx c hc' hx').pair time)

lemma stratified : IsStratifiedProduct D T f p U (homeo F) := by
  refine ⟨F.family,⟨B.closedBoundary,B.center,B.opened,B.c,B.chart,B.sub,B.I,B.intervals,B.rect⟩,
    fun z => dest F z.2 (start B z.1) (order q) (by simp [order]),?_⟩
  intro i
  refine ⟨?_,?_,?_⟩
  · intro z
    constructor
    · exact preserve F _ _ (start B z.1) i
    · intro h
      have hh := preserve F (order q).reverse ⟨p,B.center⟩ (homeo F z) i h
      change ((homeo F).symm (homeo F z)).1.val.val ∈ (D.piece i).carrier at hh
      rwa [Homeomorph.symm_apply_apply] at hh
  · intro z c hc t ht d hd hz hz' hz''
    let Z' := SliceDomain f p U (D.piece i).carrier
    let x : Z' → OverSet f U := fun w => start B w.val.1
    let a : Z' → U := fun w => w.val.2
    let s' := fun w : Z' => ((c (x w).val.val).val,(t (a w).val).val)
    have hx : Continuous x :=
      (continuous_fst.comp continuous_subtype_val).subtype_val.subtype_mk _
    have ha : Continuous a := continuous_snd.comp continuous_subtype_val
    have gx := change_chart (S := S) hx.subtype_val.subtype_val hc hz
      ((same s' z).post Prod.fst contDiff_fst)
    have ga := change_chart (S := T) ha.subtype_val ht hz'
      ((same s' z).post Prod.snd contDiff_snd)
    exact run_smooth F i (order q) ha hx (fun w => w.property)
      (ga B.c B.chart (B.sub (a z).property)) gx d hd hz''
  · intro y d hd hy
    let Z' := PieceDomain f U (D.piece i).carrier
    let x : Z' → OverSet f U := Subtype.val
    let s' := fun w : Z' => (d (x w).val.val).val
    have hx : Continuous x := continuous_subtype_val
    have gx := change_chart (S := S) hx.subtype_val.subtype_val hd hy (same s' y)
    refine ⟨?_, project_base F i hx (fun w => w.property) gx⟩
    exact run_smooth F i (order q).reverse (a := fun _ => ⟨p,B.center⟩)
      continuous_const hx (fun w => w.property)
      ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ => (B.c p).val,contDiffOn_const,
        Eventually.of_forall (fun _ => rfl)⟩ gx

lemma natural {E : Stratification R Y κ} (g : Y → X) (G : Flows B E (f ∘ g))
    (h : Intertwines F g G) (L : List (Fin q)) (a : U) (x : OverSet (f ∘ g) U) :
    g (run G L a x).val = (run F L a ⟨g x.val,x.property⟩).val := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    have e : (⟨g (step G j a x).val,(step G j a x).property⟩ : OverSet f U) =
        step F j a ⟨g x.val,x.property⟩ :=
      Subtype.ext (h j (slot B j a x))
    exact (ih (step G j a x)).trans (congrArg (fun y => (run F L a y).val) e)

theorem product : productType.{u,v,w,r,s} := by
  intro q b P _ n k M _ S X ι T p U B D f F
  refine ⟨homeo F,stratified F,fun h => ⟨fun y => h.false ((homeo F).symm y).1⟩,?_⟩
  intro m l N _ R Y κ E g G h
  exact ⟨homeo G,stratified G,stratified F,fun x a =>
    natural F g G h (order q) a (start B x)⟩

end
end JointTopology.Whitney.BoxFlow
