import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DForest
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.List.Sort

namespace JointTopology.DForest
open HandleData Set Topology Relation
universe u v w
variable {n k q : ℕ} {A : Type v} {B : Type w} {W X Y : Body.{u} n}

private theorem diskConn (k : ℕ) : ConnectedSpace (Disk k) := by
  apply isConnected_iff_connectedSpace.mp
  have h := (convex_closedBall (0 : V k) (1 : ℝ)).isConnected
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  simpa [Metric.closedBall, dist_zero_right] using! h

private theorem wallConn (hk : 2 ≤ k) : ConnectedSpace (Wall k q) := by
  have := diskConn q
  have : ConnectedSpace (Sphere k) := by
    apply isConnected_iff_connectedSpace.mp
    have h : 1 < Module.finrank ℝ (V k) := by rw [finrank_euclideanSpace_fin]; exact hk
    simpa [Metric.sphere, dist_zero_right] using!
      isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank h) (0 : V k) zero_le_one
  infer_instance

private theorem mapCC {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {f : T → U} (hf : Continuous f) {x z : T}
    (h : connectedComponent x = connectedComponent z) :
    connectedComponent (f x) = connectedComponent (f z) :=
  connectedComponent_eq (hf.image_connectedComponent_subset x
    ⟨z, h.symm ▸ mem_connectedComponent, rfl⟩)

private theorem constCC {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (x z : T) : connectedComponent x = connectedComponent z := by
  rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]

variable {a : Wall k q → X.X}

private theorem glueEq (p : Pushout X Y a) (z : Wall k q) :
    p.old (a z) = p.block (wall z) := (p.meet _ _).mpr ⟨z,rfl,rfl⟩

private theorem blockCC (p : Pushout X Y a) (z : Wall k q) (b : Handle k q) :
    connectedComponent (p.old (a z)) = connectedComponent (p.block b) := by
  have := diskConn k
  have := diskConn q
  rw [glueEq]
  exact mapCC p.blockEmb.continuous (constCC _ _)

private theorem extendColor (p : Pushout X Y a) {c : X.X → Bool} (hc : Continuous c)
    (b : Bool) (hb : ∀ z, c (a z) = b) :
    ∃ g : Y.X → Bool, Continuous g ∧ ∀ x, g (p.old x) = c x := by
  let f := Sum.elim p.old p.block
  let d := Sum.elim c (fun _ : Handle k q => b)
  have agree (x t) (h : p.old x = p.block t) : c x = b := by
    obtain ⟨z,rfl,rfl⟩ := (p.meet _ _).mp h
    exact hb z
  have same (x y) (h : f x = f y) : d x = d y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg c (p.oldEmb.injective h)
      | inr y => exact agree x y h
    | inr x =>
      cases y with
      | inl y => exact (agree y x h.symm).symm
      | inr y => rfl
  choose r hr using p.quotientMap.surjective
  have eq (x) : d (r (f x)) = d x := same _ _ (hr _)
  refine ⟨d ∘ r, p.quotientMap.continuous_iff.mpr ?_, fun x => eq (.inl x)⟩
  rw [show (d ∘ r) ∘ Sum.elim p.old p.block = d from funext eq]
  exact hc.sumElim continuous_const

variable {D : Feet W A B} {es : List B} {j : W.X → X.X}

private theorem covers (p : Pushout X Y a) (z : Wall k q)
    (h : ∀ y, ∃ x, connectedComponent y = connectedComponent (j x)) :
    ∀ y, ∃ x, connectedComponent y = connectedComponent (p.old (j x)) := by
  intro y
  obtain ⟨x,hx⟩ : ∃ x, connectedComponent y = connectedComponent (p.old x) := by
    obtain ⟨x,rfl⟩ := p.quotientMap.surjective y
    cases x with
    | inl t => exact ⟨t,rfl⟩
    | inr t => exact ⟨a z,(blockCC p z t).symm⟩
  obtain ⟨t,ht⟩ := h x
  exact ⟨t,hx.trans (mapCC p.oldEmb.continuous ht)⟩

private theorem invariant (s : A → W.X) (hs : ∀ v, D.label (s v) = v)
    (run : Run D es X j) :
    Continuous j ∧ (∀ y, ∃ x, connectedComponent y = connectedComponent (j x)) ∧
    (∀ e ∈ es, connectedComponent (j (s (D.ends e).1)) =
      connectedComponent (j (s (D.ends e).2))) ∧
    ∀ c : A → Bool, (∀ e ∈ es, c (D.ends e).1 = c (D.ends e).2) →
      ∃ g : X.X → Bool, Continuous g ∧ ∀ x, g (j x) = c (D.label x) := by
  induction run with
  | start =>
    refine ⟨continuous_id, fun y => ⟨y,rfl⟩, by simp, fun c _ => ⟨c ∘ D.label, ?_, fun _ => rfl⟩⟩
    apply continuous_def.mpr
    intro t _
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨_, ?_, D.regions (D.label x), rfl⟩
    intro y hy
    change D.label y = D.label x at hy
    change c (D.label y) ∈ t
    rw [hy]
    exact hx
  | @regular es X j Y _ i r hi hr left vertical ih =>
    obtain ⟨hj,co,ed,col⟩ := ih
    refine ⟨hi.comp hj, ?_, fun e he => mapCC hi (ed e he), ?_⟩
    · intro y
      obtain ⟨x,hx⟩ := co (r y)
      refine ⟨x, Eq.trans ?_ (mapCC hi hx)⟩
      let t := (vertical y).somePath
      simpa using mapCC t.continuous (constCC (0 : unitInterval) 1)
    · intro c hc
      obtain ⟨g,hg,hx⟩ := col c hc
      exact ⟨g ∘ r,hg.comp hr,fun x => (congrArg g (left (j x))).trans (hx x)⟩
  | @higher es X j Y k q _ hk a ha p ih =>
    obtain ⟨hj,co,ed,col⟩ := ih
    have : ConnectedSpace (Wall k q) := wallConn hk
    obtain ⟨z⟩ := (inferInstance : Nonempty (Wall k q))
    refine ⟨p.oldEmb.continuous.comp hj,covers p z co,
      fun e he => mapCC p.oldEmb.continuous (ed e he), ?_⟩
    intro c hc
    obtain ⟨g,hg,hx⟩ := col c hc
    obtain ⟨f,hf,he⟩ := extendColor p hg (g (a z)) (fun t =>
      (hg.comp ha).image_eq_of_connectedComponent_eq t z (constCC _ _))
    exact ⟨f,hf,fun x => (he _).trans (hx x)⟩
  | @one es X j Y _ e p ih =>
    obtain ⟨hj,co,ed,col⟩ := ih
    obtain ⟨l,hl⟩ := (show (D.ends e).1 ∈ range (D.label ∘ D.foot e) by rw [D.incidence]; simp)
    obtain ⟨r,hr⟩ := (show (D.ends e).2 ∈ range (D.label ∘ D.foot e) by rw [D.incidence]; simp)
    refine ⟨p.oldEmb.continuous.comp hj,covers p l co,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · have join (v : A) (t) (ht : D.label (D.foot f t) = v) :
            connectedComponent (p.old (j (s v))) = connectedComponent (p.block (wall l)) := by
          refine Eq.trans (mapCC (p.oldEmb.continuous.comp hj) ?_) (blockCC p t (wall l))
          exact connectedComponent_eq ((D.fibers v).2.subset_connectedComponent (hs v) ht)
        exact (join _ l hl).trans (join _ r hr).symm
      · exact mapCC p.oldEmb.continuous (ed f h)
    · intro c hc
      obtain ⟨g,hg,hx⟩ := col c (fun f h => hc f (List.mem_cons_of_mem _ h))
      have hb (t) : g (j (D.foot e t)) = c (D.ends e).2 := by
        rw [hx]
        have ht : D.label (D.foot e t) ∈ range (D.label ∘ D.foot e) := ⟨t,rfl⟩
        rw [D.incidence, mem_insert_iff, mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, hc e (by simp)]
        · rw [h]
      obtain ⟨f,hf,he⟩ := extendColor p hg _ hb
      exact ⟨f,hf,fun x => (he _).trans (hx x)⟩

private theorem labels (D : Feet W A B) : Function.Surjective D.label :=
  fun v => (D.fibers v).1

theorem components : componentsSpec.{u,v,w} := by
  classical
  intro n A B W Y D es j run
  choose s hs using labels D
  obtain ⟨hj,co,ed,col⟩ := invariant s hs run
  refine ⟨co, ?_⟩
  intro x z
  constructor
  · intro h
    let R := EqvGen (Edge D.ends es)
    let c := fun a => decide (R (D.label x) a)
    have hc (e) (he : e ∈ es) : c (D.ends e).1 = c (D.ends e).2 := by
      have r : R (D.ends e).1 (D.ends e).2 := .rel _ _ ⟨e,he,rfl⟩
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
        (propext ⟨fun t => EqvGen.trans _ _ _ t r,
          fun t => EqvGen.trans _ _ _ t (.symm _ _ r)⟩)
    obtain ⟨g,hg,he⟩ := col c hc
    have eq := hg.image_eq_of_connectedComponent_eq _ _ h
    rw [he,he] at eq
    have hx : c (D.label x) = true := decide_eq_true (EqvGen.refl _)
    exact of_decide_eq_true (eq.symm.trans hx)
  · have same (t) : connectedComponent (j t) = connectedComponent (j (s (D.label t))) :=
      mapCC hj (connectedComponent_eq
        ((D.fibers (D.label t)).2.subset_connectedComponent (show t ∈ _ from rfl) (hs _)))
    intro h
    refine (same x).trans (Eq.trans ?_ (same z).symm)
    generalize D.label x = a, D.label z = b at *
    induction h with
    | rel a b h =>
      obtain ⟨e,he,h⟩ := h
      simpa [h] using ed e he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik

private theorem walkExists {b : B → A × A} {R : Set A} {x y : A}
    (h : EqvGen (Edge b es) x y) :
    (∃ k, Walk b es R x k) ↔ (∃ k, Walk b es R y k) := by
  induction h with
  | rel x y h =>
    obtain ⟨e,he,h⟩ := h
    exact ⟨fun ⟨k,t⟩ => ⟨_,.step t he (.inl h)⟩,
      fun ⟨k,t⟩ => ⟨_,.step t he (.inr h)⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik


private theorem spanning [Finite A] {b : B → A × A} {R : Set A}
    (h : ∀ a, ∃ r ∈ R, EqvGen (Edge b es) r a) : Forest b es R := by
  classical
  have reach (a) : ∃ k, Walk b es R a k := by
    obtain ⟨r,hr,ha⟩ := h a
    exact (walkExists ha).mp ⟨0,.root hr⟩
  let d (a) := Nat.find (reach a)
  have shortest (a) : Walk b es R a (d a) := Nat.find_spec (reach a)
  have least (a k) (p : Walk b es R a k) : d a ≤ k := Nat.find_min' (reach a) p
  have lastEdge (a) (ha : a ∉ R) :
      ∃ x e, e ∈ es ∧ Incident b e x a ∧ d a = d x + 1 := by
    have p := shortest a
    generalize hd : d a = k at p
    cases p with
    | root hr => exact (ha hr).elim
    | @step x y l e t he hi =>
      refine ⟨x,e,he,hi,le_antisymm ?_ (Nat.succ_le_succ (least _ _ t))⟩
      rw [← hd]
      exact least _ _ (.step (shortest x) he hi)
  let Z := ↥(Rᶜ : Set A)
  choose par tube ht using fun z : Z => lastEdge z.val z.property
  have inj : Function.Injective tube := by
    intro x y he
    obtain ⟨_,hx,dx⟩ := ht x
    obtain ⟨_,hy,dy⟩ := ht y
    rw [he] at hx
    apply Subtype.ext
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hx.symm.trans hy)
    · exact h₂
    · rw [h₁,h₂] at dx
      omega
    · rw [h₁,h₂] at dx
      omega
    · exact h₁
  let : Fintype Z := Fintype.ofFinite Z
  let l := (Finset.univ : Finset Z).toList
  let cmp (x y : Z) := decide (d x.val ≤ d y.val)
  have perm := List.mergeSort_perm l cmp
  refine ⟨d,par,tube,l.mergeSort cmp,fun a => ⟨shortest a,least a⟩,ht,inj,
    perm.nodup_iff.mpr (Finset.nodup_toList _),fun z => perm.mem_iff.mpr ?_,?_⟩
  · simp [l]
  · have tr (x y z) : cmp x y = true → cmp y z = true → cmp x z = true := by
      simp only [cmp,decide_eq_true_eq]
      exact le_trans
    have tot (x y) : (cmp x y || cmp y x) = true := by
      simpa [cmp] using le_total (d x.val) (d y.val)
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort tr tot l

theorem selection : selectionSpec.{u,v,w} := by
  intro m A fin B X Y D es j run R meet
  have h (a : A) : ∃ r ∈ R, EqvGen (Edge D.ends es) r a := by
    obtain ⟨x,rfl⟩ := labels D a
    obtain ⟨z,hz,eq⟩ := meet (j x)
    exact ⟨_,hz,((components D es j run).2 z x).mp eq.symm⟩
  exact ⟨h, spanning h⟩


/-- Read the endpoints directly from the two disk centers. This also handles
a loop, whose footprint has just one component label. -/
theorem footprintEnds (label : W.X → A) (regions : ∀ v, IsOpen (label ⁻¹' {v}))
    (foot : Wall 1 q → W.X) (hf : Continuous foot) :
    ∃ b : A × A, range (label ∘ foot) = {b.1,b.2} := by
  let plus : Sphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let minus : Sphere 1 := ⟨-plus.val, by rw [norm_neg,plus.property]⟩
  let o : Disk q := ⟨0,by simp⟩
  have signs (z : Sphere 1) : z = plus ∨ z = minus := by
    have hz : |z.val 0| = 1 := by
      apply (abs_eq zero_le_one).mpr
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs] using z.property
    rcases (abs_eq zero_le_one).mp hz with h|h
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [plus] using h
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [minus,plus] using h
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hl : Continuous label := by
    apply continuous_def.mpr
    intro t _
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨_, ?_, regions (label x),rfl⟩
    intro y hy
    change label y = label x at hy
    exact show label y ∈ t from hy.symm ▸ (show label x ∈ t from hx)
  have := diskConn q
  have same (z : Sphere 1) (x : Disk q) : label (foot (z,x)) = label (foot (z,o)) :=
    ((hl.comp hf).comp (continuous_const.prodMk continuous_id)).image_eq_of_connectedComponent_eq
      x o (constCC x o)
  refine ⟨(label (foot (plus,o)),label (foot (minus,o))), ?_⟩
  ext v
  rw [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨⟨z,x⟩,rfl⟩
    rcases signs z with rfl|rfl
    · exact .inl (same _ _)
    · exact .inr (same _ _)
  · rintro (rfl|rfl)
    · exact ⟨(plus,o),rfl⟩
    · exact ⟨(minus,o),rfl⟩

end JointTopology.DForest
