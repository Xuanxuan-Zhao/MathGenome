import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTTransitions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTCoordinates

noncomputable section
open Set Filter Topology JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PTTransitions
open BordismSpec StructuredZeroSpec Result44Spec StructuredZeroCore NormalTransport.Stages
open FramedCollapseSpec (S)
open FramedCollapse (pair pair_continuous pair_quotient split)
open Result44 (same_reads)
variable {G : StructureGroup} {r q d l : ℕ} {K L : Labels}

lemma approx (a : Admissible G r q) (f : Map G r q d K.K) :
    ∃ f', Regular f' ∧ f.f.HomotopicRel f'.f {∞} := by
  obtain ⟨g,hg,H,⟨hp,h₀,h₁⟩,_⟩ := StructuredZero.approximation G r q a K.K d f
  refine ⟨g,hg,⟨{ toFun := H, continuous_toFun := H.continuous,
                   map_zero_left := h₀, map_one_left := h₁, prop' := ?_ }⟩⟩
  rintro t x rfl
  exact (hp t).trans f.based.symm

lemma post {A B : BasedSpace.{0}} (u : BasedMap A B)
    {f f' : C(S d,A)} {g g' : C(S d,B)}
    (e : ∀ x, g x = u (f x)) (e' : ∀ x, g' x = u (f' x))
    (h : f.HomotopicRel f' {∞}) : g.HomotopicRel g' {∞} := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun p => u (H p)
           continuous_toFun := u.hom.continuous.comp H.continuous
           map_zero_left := fun x => by rw [H.apply_zero,e]
           map_one_left := fun x => by rw [H.apply_one,e']
           prop' := fun t x hx => (congrArg u.hom (H.eq_fst t hx)).trans (e x).symm }⟩

open SpaceBridge
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

def relabelMap (G : StructureGroup) (r q : ℕ) (u : C(K.K,L.K)) :
    BasedMap (Target G r q K.K) (Target G r q L.K) :=
  by
    let W := stage G r q
    let A := Spaces.plus K.K
    let B := Spaces.plus L.K
    let v := TheoriesSpec.plusMap u
    let := stage_compact G r q
    let := stage_haus G r q
    let : CompactSpace A := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
    let : CompactSpace B := inferInstanceAs (CompactSpace (L.K ⊕ PUnit))
    let : T2Space A := inferInstanceAs (T2Space (K.K ⊕ PUnit))
    let : T2Space B := inferInstanceAs (T2Space (L.K ⊕ PUnit))
    let j : W × A → smash W A := fun p => smashPoint W A p.1 p.2
    have cj : Continuous j := (smashFacts W A).1
    let : T2Space (smash W A) := (smashFacts W A).2
    have hj := cj.isClosedMap.isQuotientMap cj (show Function.Surjective j from
      fun z => Quot.exists_rep z)
    let F : W × A → smash W B := fun p => smashPoint W B p.1 (v p.2)
    have base (p : W × A) (h : p.1 = W.point ∨ p.2 = A.point) :
        F p = (smash W B).point :=
      smash_base _ _ (h.imp_right fun e => (congrArg v.hom e).trans v.point_eq)
    let g : smash W A → smash W B := Quot.lift F
      (fun p t h => (base p h.1).trans (base t h.2).symm)
    exact ⟨⟨g,hj.continuous_iff.mpr (show Continuous F from
      (smashFacts W B).1.comp (continuous_fst.prodMk (v.hom.continuous.comp continuous_snd)))⟩,rfl⟩

lemma relabel_read (u : C(K.K,L.K)) {z : Target G r q K.K} {P v x}
    (h : Reads z P v x) : Reads (relabelMap G r q u z) P v (u x) := by
  obtain ⟨hv,p,hp,rfl⟩ := h
  exact ⟨hv,p,hp,rfl⟩

theorem label_exists : PTTransitionsSpec.label_exists := by
  intro G r q d K L a u f
  let F := relabelMap G r q u
  refine ⟨⟨F.hom.comp f.f,by simp only [ContinuousMap.comp_apply,f.based]; exact F.point_eq⟩,?_⟩
  intro x
  change (f.f ↑x = _ → F (f.f ↑x) = _) ∧ (Hit (F (f.f ↑x)) ↔ _) ∧ _
  refine ⟨fun e => by rw [e]; exact F.point_eq,?_,fun _ _ _ => relabel_read u⟩
  constructor
  · intro h
    by_cases e : f.f ↑x = (Target G r q K.K).point
    · rw [e,F.point_eq] at h
      exact (not_hit h).elim
    obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
    obtain ⟨Q,b,hb⟩ := h
    obtain rfl := (reads_unique (relabel_read u hv) hb).2.1
    exact ⟨_,_,hv⟩
  · rintro ⟨P,t,h⟩
    exact ⟨_,_,relabel_read u h⟩

lemma label_eq (a : Admissible G r q) {u : C(K.K,L.K)}
    {f : Map G r q d K.K} {g : Map G r q d L.K} (h : LabelsMap u f g) :
    ∀ x, g.f x = relabelMap G r q u (f.f x) := by
  intro x
  cases x with
  | none => change g.f ∞ = relabelMap G r q u (f.f ∞); rw [f.based,g.based,(relabelMap G r q u).point_eq]
  | some x =>
    by_cases e : f.f ↑x = (Target G r q K.K).point
    · change g.f ↑x = relabelMap G r q u (f.f ↑x)
      rw [e,(relabelMap G r q u).point_eq]
      exact (h x).1 e
    obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
    exact same_reads ((h x).2.2 _ _ _ hv) (relabel_read u hv)

theorem label_hom : PTTransitionsSpec.label_hom := by
  intro G r q d K L a u f f' g g' h h'
  exact post (relabelMap G r q u) (label_eq a h) (label_eq a h')

theorem susp_exists : PTTransitionsSpec.susp_exists := by
  intro G r q d l K a hl f
  obtain ⟨g,h,_⟩ := StructuredZero.stabilization G r q a K.K d f l hl
  exact ⟨g,h⟩

lemma susp_eq (a : Admissible G r q) (hl : CanAdd G l) (D : Addition G r q l K.K)
    {f : Map G r q d K.K} {g : Map G (r+l) (q+l) (d+l) K.K} (h : Susp f g)
    (p : S d × S l) : g.f (pair p) = D.map (f.f p.1,p.2) := by
  rcases p with ⟨x,y⟩
  cases x with
  | none => exact g.based.trans (by change _ = D.map (f.f ∞,y); rw [f.based,D.base])
  | some x =>
    cases y with
    | none => exact g.based.trans (D.pole _).symm
    | some y =>
      by_cases e : f.f ↑x = (Target G r q K.K).point
      · exact ((h x y).1 e).trans (by change _ = D.map (f.f ↑x,↑y); rw [e,D.base])
      obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
      exact same_reads (susp_read hl h x y hv)
        (D.action _ _ _ _ _ _ (coords_std hl) (grow_order (selfDatum P) hl) _ _ hv)

theorem susp_hom : PTTransitionsSpec.susp_hom := by
  intro G r q d l K a hl f f' g g' h h' H
  have he : Nonempty (StageSum G r q l) := by
    cases G with
    | O => exact stage_real r q l
    | SO => exact stage_oriented r q l
    | U => exact stage_complex (a.2.2 rfl).1 (a.2.2 rfl).2 (hl rfl)
    | framed => exact (a.1 rfl).elim
  obtain ⟨D⟩ := labeled_addition a hl he.some K.K
  obtain ⟨H⟩ := H
  let j : I × S d × S l → I × S (d+l) := Prod.map id pair
  have cj : Continuous j := continuous_id.prodMap pair_continuous
  have hj : IsQuotientMap j := cj.isClosedMap.isQuotientMap cj
    (Function.surjective_id.prodMap pair_quotient.surjective)
  let F := fun p : I × S d × S l => D.map (H (p.1,p.2.1),p.2.2)
  let B := Target G (r+l) (q+l) K.K
  let J : I × S (d+l) → B := fun p => p.2.elim B.point
    (fun v => F (p.1,split (d := d) (l := l) v))
  have eq (t : I) (p : S d × S l) : J (t,pair p) = F (t,p) := by
    rcases p with ⟨x,y⟩
    cases x with
    | none =>
      change B.point = D.map (H (t,∞),y)
      rw [H.eq_fst t (mem_singleton _),f.based,D.base]
    | some x =>
      cases y with
      | none => exact (D.pole _).symm
      | some y =>
        exact congrArg (fun p : V d × V l => F (t,↑p.1,↑p.2))
          ((Fin.appendHomeomorph d l).symm_apply_apply (x,y))
  have c : Continuous J := by
    apply hj.continuous_iff.mpr
    rw [show J ∘ j = F from funext fun p => eq _ _]
    exact D.map.continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  refine ⟨{ toFun := J, continuous_toFun := c, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := (pair_quotient (d := d) (l := l)).surjective x
    rw [eq,susp_eq a hl D h]
    simp only [F,H.apply_zero]
  · intro x
    obtain ⟨p,rfl⟩ := (pair_quotient (d := d) (l := l)).surjective x
    rw [eq,susp_eq a hl D h']
    simp only [F,H.apply_one]
  · rintro t x rfl
    exact g.based.symm

open NormalTransport Result44.NormalMap StructuredPerturbation

lemma plane_ext {P Q : Grass G r q} (b : Module.Basis (Fin r) ℝ P.space)
    (c : Module.Basis (Fin r) ℝ Q.space)
    (h : ∀ i, (b i).val = (c i).val) (s : P.sign b = Q.sign c) : P = Q := by
  have le {U W : Submodule ℝ (V q)} (e : Module.Basis (Fin r) ℝ U)
      (k : ∀ i, (e i).val ∈ W) : U ≤ W := by
    intro v hv
    let x : U := ⟨v,hv⟩
    have eq := congrArg (fun y : U => y.val) (e.sum_repr x)
    rw [Submodule.coe_sum] at eq
    change x.val ∈ W
    rw [← eq]
    exact W.sum_mem fun i _ => W.smul_mem (e.repr x i) (k i)
  have eq : P.space = Q.space := le_antisymm
    (le b fun i => by rw [h]; exact (c i).property)
    (le c fun i => by rw [← h]; exact (b i).property)
  by_cases hg : G = .SO
  · cases P with
    | mk p _ _ _ a oa _ =>
      cases Q with
      | mk t _ _ _ u ou _ =>
        change p = t at eq
        subst t
        have bc : b = c := by ext i j; exact congrFun (h i) j
        subst c
        change a b = u b at s
        have au : a = u := by
          funext v
          rw [(oa hg b v).2,(ou hg b v).2,s]
        subst u
        rfl
  exact unsigned_eq hg eq

lemma carried {m : ℕ} (i : Inclusion G q (q+l)) {a : Datum G r m q}
    {b : Datum G r m (q+l)} (h : Carries a b id i.L) :
    b.plane = (i.change (selfDatum a.plane)).plane := by
  let e := (Module.finBasisOfFinrankEq ℝ _ a.plane.rank).map a.iso.symm
  obtain ⟨v,hv,ev⟩ := carries_basis h e
  exact plane_ext (v.map b.iso) (e.map (i.change a).iso)
    (fun k => (ev k).2) (hv.trans (i.orient_eq a e).symm)

lemma finite_family (a : Admissible G r q) (D : FiberTarget G r q K.K)
    (P : D.T → Grass G r q) (x : D.T → K.K)
    (h : ∀ t : D.T, Reads (D.e.symm ↑t) (P t) (D.v t) (x t)) :
    Family (fun t => selfDatum (P t)) ∧ Continuous x := by
  have graphs : HasGraphs G r q K.K := by
    cases G with
    | O => exact o_graphs
    | SO => exact so_graphs
    | U => exact u_graphs (a.2.2 rfl).1 (a.2.2 rfl).2
    | framed => exact (a.1 rfl).elim
  let z := fun t : D.T => D.move (D.e.symm ↑t) ↑(0 : V q) 1
  have hz (t : D.T) : Reads (z t) (P t) 0 (x t) := by
    simpa using D.move_read (h t) ((P t).space.zero_mem) (one_ne_zero : (1:ℝ) ≠ 0)
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t =>
    D.move_cont (D.e.symm.continuous.comp OnePoint.continuous_coe).continuousAt
      continuousAt_const continuousAt_const (Eventually.of_forall fun y =>
        D.move_ok (h y) (Submodule.zero_mem _) (fun e => (one_ne_zero e).elim))
  suffices ∀ t : D.T, (∃ U : Set D.T, IsOpen U ∧ t ∈ U ∧
      ∃ b : ∀ y : U, Module.Basis (Fin r) ℝ (P y.val).space,
        (∀ i, Continuous (fun y : U => (b y i).val)) ∧
        ∃ s, ∀ y, (P y.val).sign (b y) = s) ∧ ContinuousAt x t by
    refine ⟨?_,continuous_iff_continuousAt.mpr fun t => (this t).2⟩
    intro t
    obtain ⟨U,o,m,b,c,s,hs⟩ := (this t).1
    refine ⟨U,o,m,b,c,c,fun y => ?_⟩
    have e (y : U) : (b y).map (selfDatum (P y.val)).iso = b y := by ext; rfl
    rw [e,e]
    exact (hs y).trans (hs ⟨t,m⟩).symm
  intro t
  obtain ⟨m,C,hC⟩ := graphs (z t) ⟨_,_,hz t⟩
  let U := z ⁻¹' C.source
  have o : IsOpen U := C.isOpen.preimage cz
  have localData (y : U) : C.lab (z y) = x y ∧
      ∃ b : Module.Basis (Fin r) ℝ (P y).space,
        (∀ i, (b i).val = C.B i (C.get (z y)).2) ∧ (P y).sign b = C.sign := by
    obtain ⟨Q,b,hb,s,hr⟩ := C.write (z y) y.property (C.get (z y))
    rw [C.restore _ y.property] at hr
    obtain ⟨rfl,_,e⟩ := reads_unique hr (hz y)
    exact ⟨e,b,hb,s⟩
  constructor
  · choose b hb hs using fun y => (localData y).2
    refine ⟨U,o,hC,b,fun i => ?_,C.sign,hs⟩
    have cg : Continuous (fun y : U => C.get (z y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (C.readCont _ y.property).comp_of_eq (cz.comp (continuous_subtype_val (p := fun y => y ∈ U))).continuousAt rfl
    exact ((C.smooth i).continuous.comp cg.snd).congr fun y => (hb y i).symm
  · exact ((C.labCont _ hC).comp cz.continuousAt).congr
      (by filter_upwards [o.mem_nhds (show t ∈ U from hC)] with y hy
          exact (localData ⟨y,hy⟩).1)

lemma widened_family {B : Type} [TopologicalSpace B] (a : Admissible G r q)
    (hl : Room G l) (P : B → Grass G r q) (x : C(B,K.K)) (v : C(B,V q))
    (hf : Family (fun t => selfDatum (P t)))
    (h : ∀ t, ∃ z : Target G r q K.K, Reads z (P t) (v t) (x t)) :
    ∃ F : C(B,Target G r (q+l) K.K), ∀ t,
      Reads (F t) ((widening q hl).change (selfDatum (P t))).plane
        (Fin.append (v t) (0 : V l)) (x t) := by
  let i := widening q hl
  let A := fun t => i.change (selfDatum (P t))
  have ha : Family A := Inclusion.family (fun _ => i) hf
    (fun _ _ c => i.L.continuous_of_finiteDimensional.comp c)
  have ad : Admissible G r (q+l) := ⟨a.1,by exact a.2.1.trans (Nat.le_add_right _ _),
    fun e => ⟨(a.2.2 e).1,(a.2.2 e).2.add (hl.1 e)⟩⟩
  have hv (t) : v t ∈ (P t).space := (h t).choose_spec.1
  by_cases hr : 0 < r
  · exact family_reads ha ad hr x ⟨i.L ∘ v,i.L.continuous_of_finiteDimensional.comp v.continuous⟩
      (fun t => ⟨v t,hv t,rfl⟩)
  have er : r = 0 := by omega
  subst r
  have zero (t) : Fin.append (v t) (0 : V l) = 0 := by
    let b := Module.finBasisOfFinrankEq ℝ _ (P t).rank
    have e : (⟨v t,hv t⟩ : (P t).space) = 0 :=
      b.equivFun.injective (Subsingleton.elim _ _)
    have e' : v t = 0 := congrArg Subtype.val e
    change i.L (v t) = 0
    rw [e',map_zero]
  simp only [zero]
  let := stage_compact G 0 (q+l)
  let := stage_haus G 0 (q+l)
  suffices ∃ f : C(B,stage G 0 (q+l)), ∀ t, Chart (A t).plane 0 (f t) by
    obtain ⟨f,hf⟩ := this
    exact centers_of_chart A x f hf
  cases G with
  | O => exact chart_O ha
  | U => exact chart_U (ad.2.2 rfl).2 ha
  | framed => exact (a.1 rfl).elim
  | SO =>
    obtain ⟨c,_,_⟩ := frame_factor (0 : V 0 →ₗ[ℝ] V (q+l))
      (fun _ _ _ => Subsingleton.elim _ _)
    refine ⟨ContinuousMap.const _ (oval c),fun t => ?_⟩
    obtain ⟨z,_,p,⟨_,_,b,_,_,s,_⟩,_⟩ := h t
    refine ⟨c,0,b.map (i.equiv _),rfl,fun j => Fin.elim0 j,?_,by intro j; exact (congrFun (map_zero c.eval) j.val).symm⟩
    change (P t).sign _ = 1
    convert s using 2
    ext j
    simp

lemma inclusion (a : Admissible G r q) (hl : Room G l) (K : Labels) :
    ∃ F : BasedMap (Target G r q K.K) (Target G r (q+l) K.K),
      ∀ z P v t, Reads z P v t →
        Reads (F z) ((widening q hl).change (selfDatum P)).plane
          (Fin.append v (0 : V l)) t := by
  obtain ⟨D⟩ := fiber_target a K.K
  obtain ⟨E⟩ := fiber_target (G := G) (r := r) (q := q+l)
    ⟨a.1,a.2.1.trans (Nat.le_add_right _ _),fun e =>
      ⟨(a.2.2 e).1,(a.2.2 e).2.add (hl.1 e)⟩⟩ K.K
  let := D.haus
  let := E.haus
  choose P x h _ using D.fiber
  obtain ⟨hf,cx⟩ := finite_family a D P x h
  obtain ⟨F,hF⟩ := widened_family a hl P ⟨x,cx⟩ ⟨D.v,D.proper.continuous⟩ hf
    (fun t => ⟨_,h t⟩)
  have pp : IsProperMap (fun t => (D.v t,(0 : V l))) :=
    isProperMap_of_comp_of_t2 (D.proper.continuous.prodMk continuous_const)
      continuous_fst D.proper
  obtain ⟨g,gb,gr⟩ := extend_at_pole E.e E.v E.proper.continuous _ E.point F F.continuous
    _ ((Fin.appendHomeomorph q l).isProperMap.comp pp) (fun t => by
      obtain ⟨u,e,k,_⟩ := E.read (hF t)
      exact ⟨u,e,k⟩)
  refine ⟨⟨g.comp ⟨D.e,D.e.continuous⟩,?_⟩,?_⟩
  · change g (D.e _) = _
    rw [D.point,gb]
  intro z Q v y hy
  obtain ⟨t,e,_,_⟩ := D.read hy
  have eq := D.e.symm_apply_eq.mpr e.symm
  have ht := h t
  rw [eq] at ht
  obtain ⟨rfl,rfl,rfl⟩ := reads_unique ht hy
  change Reads (g (D.e z)) _ _ _
  rw [e,gr]
  exact hF t

theorem inc_exists : PTTransitionsSpec.inc_exists := by
  intro G r q d l K a hl f
  have room : Room G l := ⟨hl,fun h => (a.1 h).elim⟩
  obtain ⟨F,hF⟩ := inclusion a room K
  refine ⟨⟨F.hom.comp f.f,by simp only [ContinuousMap.comp_apply,f.based]; exact F.point_eq⟩,?_⟩
  intro x
  change (f.f ↑x = _ → F (f.f ↑x) = _) ∧ (Hit (F (f.f ↑x)) ↔ _) ∧ _
  refine ⟨fun e => by rw [e]; exact F.point_eq,?_,?_⟩
  · constructor
    · intro h
      by_cases e : f.f ↑x = (Target G r q K.K).point
      · rw [e,F.point_eq] at h
        exact (not_hit h).elim
      obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
      obtain ⟨Q,b,hb⟩ := h
      have he := (reads_unique (hF _ _ _ _ hv) hb).2.1
      have ev : v = 0 := (widening q room).inj (he.trans (map_zero (widening q room).L).symm)
      subst v
      exact ⟨_,_,hv⟩
    · rintro ⟨P,t,h⟩
      have hr := hF _ _ _ _ h
      rw [show Fin.append (0 : V q) (0 : V l) = 0 from (FramedCollapse.join q l).map_zero] at hr
      exact ⟨_,_,hr⟩
  · intro m A B hc v t h
    rw [carried (widening q room) hc]
    exact hF _ _ _ _ h

theorem inc_hom : PTTransitionsSpec.inc_hom := by
  intro G r q d l K a hl f f' g g' h h'
  have room : Room G l := ⟨hl,fun e => (a.1 e).elim⟩
  obtain ⟨F,hF⟩ := inclusion a room K
  have eq (u : Map G r q d K.K) (w : Map G r (q+l) d K.K) (hw : Include u w) :
      ∀ x, w.f x = F (u.f x) := by
    intro x
    cases x with
    | none => change w.f ∞ = F (u.f ∞); rw [u.based,w.based,F.point_eq]
    | some x =>
      by_cases e : u.f ↑x = (Target G r q K.K).point
      · change w.f ↑x = F (u.f ↑x)
        rw [e,F.point_eq]
        exact (hw x).1 e
      obtain ⟨P,v,t,hv⟩ := reads_exists a _ e
      exact same_reads ((hw x).2.2 _ (selfDatum P) _ ((widening q room).carries _) _ _ hv)
        (hF _ _ _ _ hv)
  exact post F (eq f g h) (eq f' g' h')

theorem inc_entry : PTTransitionsSpec.inc_entry := by
  intro G r q d l K n X i h a b hl f g hg
  obtain ⟨f',reg,p⟩ := approx a f
  obtain ⟨g',hg'⟩ := inc_exists a hl f'
  have path := inc_hom a hl hg hg' p
  exact (Quot.sound (Step.path p)).trans ((Quot.sound (Step.inc hl reg hg')).trans
    (Quot.sound (Step.path path.symm)))

theorem label_entry : PTTransitionsSpec.label_entry := by
  intro G r q d K L n X i h a u f g hg
  obtain ⟨f',reg,p⟩ := approx a f
  obtain ⟨g',hg'⟩ := label_exists a u f'
  have path := label_hom a u hg hg' p
  exact (Quot.sound (Step.path p)).trans ((Quot.sound (Step.label u reg hg')).trans
    (Quot.sound (Step.path path.symm)))

theorem susp_entry : PTTransitionsSpec.susp_entry := by
  intro G r q d l K n X i h a b hl f g hg
  obtain ⟨f',reg,p⟩ := approx a f
  obtain ⟨g',hg'⟩ := susp_exists a hl f'
  have path := susp_hom a hl hg hg' p
  exact (Quot.sound (Step.path p)).trans ((Quot.sound (Step.susp hl reg hg')).trans
    (Quot.sound (Step.path path.symm)))

end IndexGeometry.TOP05.PTTransitions
