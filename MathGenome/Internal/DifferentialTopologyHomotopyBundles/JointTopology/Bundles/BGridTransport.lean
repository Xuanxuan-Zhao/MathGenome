import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGridTransport

noncomputable section
namespace JointTopology.Grid
open unitInterval Bundles Specs.Geo0702.Core.Principal
universe u v w
variable {X B E Y : Type u} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace E] [TopologicalSpace Y]
  {D : B → Type v} [∀ b, TopologicalSpace (D b)] {A : Type u}
  {inc : ∀ b, D b → E} {op : A → ∀ b, D b → D b → D b}
  {F : Type w} [TopologicalSpace F]

structure Coordinates (inc : ∀ b, D b → E) (op : A → ∀ b, D b → D b → D b)
    (F : Type w) [TopologicalSpace F] where
  U : Set B
  e : ∀ b, b ∈ U → D b ≃ₜ F
  model : A → F → F → F
  law : ∀ b h a v w, e b h (op a b v w) = model a (e b h v) (e b h w)
  read : ∀ {Z : Type u} [TopologicalSpace Z] (f : Z → B) (h : ∀ z, f z ∈ U)
    (v : ∀ z, D (f z)), Continuous (fun z => inc _ (v z)) →
      Continuous (fun z => e _ (h z) (v z))
  write : ∀ {Z : Type u} [TopologicalSpace Z] (f : Z → B) (h : ∀ z, f z ∈ U)
    (v : Z → F), Continuous f → Continuous v →
      Continuous (fun z => inc _ ((e _ (h z)).symm (v z)))

def Joint (inc : ∀ b, D b → E) {f g : Y → B}
    (m : ∀ y, D (f y) ≃ₜ D (g y)) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] (y : Z → Y) (v : ∀ z, D (f (y z))),
    Continuous y → Continuous (fun z => inc _ (v z)) →
      Continuous (fun z => inc _ (m (y z) (v z)))

structure Link (inc : ∀ b, D b → E) (op : A → ∀ b, D b → D b → D b)
    (K : Y → Prop) (f g : Y → B) where
  m : ∀ y, D (f y) ≃ₜ D (g y)
  fw : Joint inc m
  bw : Joint inc (fun y => (m y).symm)
  fixed : ∀ y, K y → ∀ v, inc _ (m y v) = inc _ v
  law : ∀ y a v w, m y (op a _ v w) = op a _ (m y v) (m y w)

variable {K : Y → Prop} {f g l : Y → B}

def Link.comp (p : Link inc op K f g) (q : Link inc op K g l) : Link inc op K f l where
  m y := (p.m y).trans (q.m y)
  fw y v hy hv := q.fw y _ hy (p.fw y v hy hv)
  bw y v hy hv := p.bw y _ hy (q.bw y v hy hv)
  fixed y h v := (q.fixed y h _).trans (p.fixed y h v)
  law y a v w := by simp only [Homeomorph.trans_apply, p.law, q.law]

private theorem paste (c : Coordinates inc op F) (_hf : Continuous f) (hg : Continuous g)
    {S T : Set Y} (hs : IsClosed S) (ht : IsClosed T) (cover : ∀ y, y ∈ S ∨ y ∈ T)
    (a : ∀ y ∈ S, f y ∈ c.U) (b : ∀ y ∈ S, g y ∈ c.U)
    (m : ∀ y, D (f y) ≃ₜ D (g y))
    (coord : ∀ y (h : y ∈ S) v, c.e _ (b y h) (m y v) = c.e _ (a y h) v)
    (fixed : ∀ y ∈ T, ∀ v, inc _ (m y v) = inc _ v) : Joint inc m := by
  intro Z _ y v hy hv
  let s := y ⁻¹' S
  let t := y ⁻¹' T
  have eq : s ∪ t = Set.univ := Set.eq_univ_of_forall fun z => cover (y z)
  rw [← continuousOn_univ, ← eq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hs.preimage hy) (ht.preimage hy)
  · rw [continuousOn_iff_continuous_domRestrict]
    have r := c.read (fun z : s => f (y z.val)) (fun z => a _ z.property)
      (fun z => v z.val) (hv.comp continuous_subtype_val)
    refine (c.write (fun z : s => g (y z.val)) (fun z => b _ z.property) _
      ((hg.comp hy).comp continuous_subtype_val) r).congr ?_
    intro z
    exact congrArg (inc _) ((c.e _ (b _ z.property)).symm_apply_eq.mpr
      (coord _ z.property _).symm)
  · exact hv.continuousOn.congr fun z hz => fixed _ hz _

private theorem elementary (c : Coordinates inc op F) (hf : Continuous f) (hg : Continuous g)
    {S T : Set Y} (hs : IsClosed S) (ht : IsClosed T) (cover : ∀ y, y ∈ S ∨ y ∈ T)
    (a : ∀ y ∈ S, f y ∈ c.U) (b : ∀ y ∈ S, g y ∈ c.U)
    (same : ∀ y, y ∈ T ∨ K y → f y = g y) :
    Nonempty (Link inc op K f g) := by
  classical
  have point (y : Y) : ∃ m : D (f y) ≃ₜ D (g y),
      (∀ h : y ∈ S, ∀ v, c.e _ (b y h) (m v) = c.e _ (a y h) v) ∧
      ((y ∈ T ∨ K y) → ∀ v, inc _ (m v) = inc _ v) ∧
      ∀ i v w, m (op i _ v w) = op i _ (m v) (m w) := by
    by_cases h : y ∈ T ∨ K y
    · have e := same y h
      generalize b y = byMem
      generalize g y = s at byMem e ⊢
      subst s
      exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · have hy := (cover y).resolve_right (fun ht => h (.inl ht))
      refine ⟨(c.e _ (a y hy)).trans (c.e _ (b y hy)).symm, ?_, fun h' => (h h').elim, ?_⟩
      · intro _ v
        simp
      · intro i v w
        apply (c.e _ (b y hy)).injective
        simp [c.law]
  choose m hm using point
  refine ⟨m, paste c hf hg hs ht cover a b m (fun y => (hm y).1)
    (fun y h => (hm y).2.1 (.inl h)), ?_, fun y h => (hm y).2.1 (.inr h),
    fun y => (hm y).2.2⟩
  apply paste c hg hf hs ht cover b a
  · intro y h v
    simpa using ((hm y).1 h ((m y).symm v)).symm
  · intro y h v
    simpa using ((hm y).2.1 (.inl h) ((m y).symm v)).symm

private theorem assemble (H : C(X × I,B)) {covered : Set B → Prop}
    (grid : Subdivision H covered)
    (localChart : ∀ S, covered S → ∃ (F : Type w) (_ : TopologicalSpace F)
      (c : Coordinates inc op F), S ⊆ c.U) :
    Nonempty (Transport H inc op) := by
  obtain ⟨n,d,h0,hn,steps⟩ := grid
  let K := fun y : X × I => ∀ s t : I, H (y.1,s) = H (y.1,t)
  let start := fun y : X × I => H (y.1,0)
  let cut := fun k (y : X × I) => H (y.1,min y.2 (d k))
  have hc (k) : Continuous (cut k) :=
    H.continuous.comp (continuous_fst.prodMk (continuous_snd.min continuous_const))
  have chain (k : ℕ) (hk : k ≤ n) : Nonempty (Link inc op K start (cut k)) := by
    induction k with
    | zero =>
      have he : cut 0 = start := by
        funext y
        simp only [cut, start, h0, min_eq_right unitInterval.nonneg']
      rw [he]
      exact ⟨fun _ => Homeomorph.refl _, fun _ _ _ h => h, fun _ _ _ h => h,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨p⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨le,hs⟩ := steps k hk
      obtain ⟨F,top,c,hc'⟩ := localChart _ hs
      have r : Nonempty (Link inc op K (cut k) (cut (k+1))) := by
        refine elementary c (hc k) (hc (k+1))
          (S := {y | d k ≤ y.2}) (T := {y | y.2 ≤ d k})
          (isClosed_le continuous_const continuous_snd)
          (isClosed_le continuous_snd continuous_const) (fun y => le_total (d k) y.2) ?_ ?_ ?_
        · intro y h
          exact hc' ⟨(y.1,min y.2 (d k)), ⟨Set.mem_univ _, le_min h le_rfl,
            (min_le_right _ _).trans le⟩, rfl⟩
        · intro y h
          exact hc' ⟨(y.1,min y.2 (d (k+1))), ⟨Set.mem_univ _, le_min h le,
            min_le_right _ _⟩, rfl⟩
        · rintro y (h | h)
          · change y.2 ≤ d k at h
            simp only [cut, min_eq_left h, min_eq_left (h.trans le)]
          · exact h _ _
      exact r.map p.comp
  have he : cut n = H := by
    funext y
    simp only [cut, hn, min_eq_left unitInterval.le_one']
  have full := chain n le_rfl
  rw [he] at full
  obtain ⟨p⟩ := full
  refine ⟨fun x s t => (p.m (x,s)).symm.trans (p.m (x,t)), ?_, ?_, ?_, ?_, ?_⟩
  · intro Z _ x s t v hx hs ht hv
    exact p.fw (fun z => (x z,t z)) (fun z => (p.m (x z,s z)).symm (v z))
      (hx.prodMk ht) (p.bw (fun z => (x z,s z)) v (hx.prodMk hs) hv)
  · intro x s v
    exact (p.m (x,s)).apply_symm_apply v
  · intro x s t
    rfl
  · intro x h s t v
    refine (p.fixed (x,t) h ((p.m (x,s)).symm v)).trans ?_
    simpa using (p.fixed (x,s) h ((p.m (x,s)).symm v)).symm
  · intro x s t a v w
    have inv : (p.m (x,s)).symm (op a _ v w) =
        op a _ ((p.m (x,s)).symm v) ((p.m (x,s)).symm w) := by
      apply (p.m (x,s)).injective
      simp [p.law]
    simp only [Homeomorph.trans_apply, inv]
    exact p.law (x,t) a _ _

section Local
variable {p : E → B} {M : Type u} [TopologicalSpace M] (c : LocalChart p M)

private def restrictPoint {b : B} (h : b ∈ c.baseSet) (v : Fiber p b) :
    p ⁻¹' c.baseSet := ⟨v.val, show p v.val ∈ c.baseSet from v.property.symm ▸ h⟩

private def unchart (b : B) (h : b ∈ c.baseSet) (w : M) : Fiber p b :=
  ⟨(c.trivialization.symm (⟨b,h⟩,w)).val, by
    simpa using (c.over_base (c.trivialization.symm (⟨b,h⟩,w))).symm⟩

private def fiberChart (b : B) (h : b ∈ c.baseSet) : Fiber p b ≃ₜ M where
  toFun v := (c.trivialization (restrictPoint c h v)).2
  invFun := unchart c b h
  left_inv v := by
    apply Subtype.ext
    have eq : ((⟨b,h⟩ : c.baseSet),(c.trivialization (restrictPoint c h v)).2) =
        c.trivialization (restrictPoint c h v) :=
      Prod.ext (Subtype.ext ((c.over_base (restrictPoint c h v)).trans v.property).symm) rfl
    change (c.trivialization.symm (⟨b,h⟩,(c.trivialization (restrictPoint c h v)).2)).val = v.val
    rw [eq, Homeomorph.symm_apply_apply]
    rfl
  right_inv w := congrArg Prod.snd (c.trivialization.apply_symm_apply (⟨b,h⟩,w))
  continuous_toFun := (c.trivialization.continuous.comp
    (continuous_subtype_val.subtype_mk (fun v : Fiber p b => (restrictPoint c h v).property))).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      ((continuous_const (y := (⟨b,h⟩ : c.baseSet))).prodMk continuous_id))

private def fromChart (o : A → ∀ b, Fiber p b → Fiber p b → Fiber p b)
    (m : A → M → M → M)
    (law : ∀ b h a v w, fiberChart c b h (o a b v w) =
      m a (fiberChart c b h v) (fiberChart c b h w)) :
    Coordinates (D := Fiber p) (fun _ v => v.val) o M where
  U := c.baseSet
  e := fiberChart c
  model := m
  law := law
  read _f h v hv := (c.trivialization.continuous.comp
    (hv.subtype_mk (fun z => (restrictPoint c (h z) (v z)).property))).snd
  write _f h _v hf hv := continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
    ((hf.subtype_mk h).prodMk hv))
end Local

theorem ordinary : Expected.ordinary.{u} := by
  intro X B E J _ _ _ F _ P H grid
  refine assemble.{u,u,u} H grid ?_
  rintro S ⟨j,c,_,hs⟩
  exact ⟨F j, inferInstance, fromChart c _ (fun a _ _ => a.elim)
    (fun _ _ a => a.elim), hs⟩

theorem principal : Expected.principal.{u} := by
  intro X B E G _ _ _ _ _ P H grid
  refine assemble.{u,u,u} H grid ?_
  rintro S ⟨c,_,hs⟩
  let d : LocalChart P.proj G :=
    ⟨c.baseSet,c.isOpen_baseSet,c.trivialization,c.over_base⟩
  refine ⟨G, inferInstance, fromChart d (actOp P) (fun g v _ => v * g) ?_, hs⟩
  intro b h a v w
  exact c.equivariant (restrictPoint d h v) a
    (restrictPoint d h (actOp P a b v w)).property

theorem vector : Expected.vector.{u} := by
  intro X B _ _ 𝕜 _ V H grid
  refine assemble.{u,0,0} H grid ?_
  rintro S ⟨c,lin,hs⟩
  let m : Option (ULift.{u} 𝕜) → V.F → V.F → V.F :=
    fun a v w => match a with
    | none => v + w
    | some r => r.down • v
  refine ⟨V.F, inferInstance, ⟨c.baseSet, fun b h =>
    (c.continuousLinearEquivAt 𝕜 b h).toHomeomorph, m, ?_, ?_, ?_⟩, hs⟩
  · intro b h a v w
    cases a with
    | none => exact map_add (c.continuousLinearEquivAt 𝕜 b h) v w
    | some r => exact map_smul (c.continuousLinearEquivAt 𝕜 b h) r.down v
  · intro Z _ f h v hv
    exact (c.continuousOn.comp_continuous hv (fun z => c.mem_source.mpr (h z))).snd
  · intro Z _ f h v hf hv
    exact c.continuousOn_symm.comp_continuous (hf.prodMk hv)
      (fun z => ⟨h z, Set.mem_univ _⟩)

end JointTopology.Grid
