import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DForest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBallTube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeProtectedSharp
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeProtectedRounding
import Batteries.Tactic.OpenPrivate

namespace JointTopology.NoMinima
open HandleData SurgeryData MorseData Set Topology
open private extendColor wallConn constCC diskConn from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DForest
universe u
variable {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} {D : Collared C}
  {ks : List ℕ}

/-- Read the height on a presentation in which all indices are positive. -/
theorem ofPresentation (height : TraceMorse.heightType.{u})
    (pr : relativePresentation D ks) (positive : 0 ∉ ks) :
    ∃ f : C.W.X → ℝ, IsMorse C.W.smooth f ∧
      (∀ x, ¬ HasIndex C.W.smooth f x 0) ∧
      MapsTo f univ (Icc 0 1) ∧ MapsTo f (boundary C.W.smooth)ᶜ (Ioo 0 1) ∧
      level f 0 = range C.incoming.map ∧ level f 1 = range C.outgoing.map ∧
      IsRegularLevel C.W.smooth f 0 ∧ IsRegularLevel C.W.smooth f 1 := by
  obtain ⟨f,hm,hf,h₀,h₁,r₀,r₁,_,c,_,hi,hc⟩ := height D ks pr
  refine ⟨f,hm,?_,fun x _ => hf x,?_,h₀,h₁,r₀,r₁⟩
  · rintro x ⟨e,g,_,⟨he,rfl⟩,hz⟩
    obtain ⟨i,rfl⟩ := (hc x).mp ⟨e,g,he⟩
    obtain ⟨b,h,_,⟨hb,rfl⟩,hk⟩ := hi i
    have eq := (Hessian.change C.W.smooth f (c i) b e h g he hb.1).2.2.1
    apply positive
    rw [← hz, ← eq, hk]
    exact List.get_mem _ _
  · intro x hx
    refine ⟨(hf x).1.lt_of_ne ?_, (hf x).2.lt_of_ne ?_⟩
    · intro h
      obtain ⟨a,rfl⟩ := (show x ∈ range C.incoming.map by rw [← h₀]; exact h.symm)
      exact hx (C.incoming.incl a).property
    · intro h
      obtain ⟨a,rfl⟩ := (show x ∈ range C.outgoing.map by rw [← h₁]; exact h)
      exact hx (C.outgoing.incl a).property

variable {n k q : ℕ} {X Y : Body.{u} n}

/-- The old body is a retract after a regular collar extension. -/
lemma layerRetraction {L : Closed.{u} (n-1)} (s : Layer X Y L) [CompactSpace X.X] :
    CompactSpace Y.X ∧ ∃ r : Y.X → X.X, Continuous r ∧ Function.LeftInverse r s.old := by
  let := L.closed.1
  let := Y.smooth.topologicalManifold.hausdorff
  let f := Sum.elim s.old s.strip
  let g := Sum.elim (id : X.X → X.X) (fun p : L.X × unitInterval => (s.foot p.1).val)
  have cf : Continuous f :=
    (continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).sumElim s.stripEmb.continuous
  have sur : Function.Surjective f := by
    intro y
    rcases (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial) with
      ⟨p,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨.inr p,rfl⟩
    · exact ⟨.inl x,rfl⟩
  have agree (x) (p : L.X × unitInterval) (h : s.old x = s.strip p) :
      x = (s.foot p.1).val := by
    have hp := (s.meet p).mp ⟨x,h⟩
    apply s.oldEmb.2.1
    rw [h, ← s.bottom, ← hp, Prod.mk.eta]
  have same (a b) (h : f a = f b) : g a = g b := by
    rcases a with x|p <;> rcases b with y|t
    · exact s.oldEmb.2.1 h
    · exact agree x t h
    · exact (agree y p h.symm).symm
    · exact congrArg (fun z => (s.foot z.1).val) (s.stripEmb.injective h)
  choose i hi using (show Function.Surjective f from sur)
  have eq (a) : g (i (f a)) = g a := same _ _ (hi _)
  refine ⟨sur.compactSpace cf,g ∘ i,(cf.isClosedMap.isQuotientMap cf sur).continuous_iff.mpr ?_,
    fun x => eq (.inl x)⟩
  rw [show (g ∘ i) ∘ f = g from funext eq]
  have ct : Continuous (Subtype.val ∘ s.foot) :=
    continuous_iff_continuousAt.mpr fun x => (s.footEmb.1 x).1
  exact continuous_id.sumElim (ct.comp continuous_fst)

lemma compactPushout {a : Wall k q → X.X} (p : Pushout X Y a) [CompactSpace X.X] :
    CompactSpace Y.X := by
  let := HandleBlock.diskCompact k
  let := HandleBlock.diskCompact q
  exact p.quotientMap.surjective.compactSpace p.quotientMap.continuous

lemma higherColor {I : Type u} {bottom : Set I} {i : I → X.X} {j : I → Y.X}
    (p : Presentation bottom X i ks Y j) [CompactSpace X.X]
    (high : ∀ k ∈ ks, 2 ≤ k) {c : X.X → Bool} (hc : Continuous c) :
    CompactSpace Y.X ∧ ∃ g : Y.X → Bool, Continuous g ∧
      (∀ x, g (j x) = c (i x)) ∧ range c ⊆ range g := by
  induction p with
  | start => exact ⟨inferInstance,c,hc,fun _ => rfl,Subset.rfl⟩
  | rename _ f hf ih =>
    obtain ⟨hX,g,hg,eq,sub⟩ := ih high
    obtain ⟨hf,r,hr,l,s⟩ := hf
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
    have cr : Continuous r := continuous_iff_continuousAt.mpr fun x => (hr x).1
    refine ⟨s.surjective.compactSpace cf,g ∘ r,hg.comp cr,fun x => ?_,sub.trans ?_⟩
    · simp only [Function.comp_apply,l _,eq]
    · rintro _ ⟨x,rfl⟩
      exact ⟨f x,congrArg g (l x)⟩
  | collar _ step _ ih =>
    obtain ⟨hX,g,hg,eq,sub⟩ := ih high
    obtain ⟨hY,r,hr,l⟩ := layerRetraction step
    refine ⟨hY,g ∘ r,hg.comp hr,fun x => ?_,sub.trans ?_⟩
    · simp only [Function.comp_apply,l _,eq]
    · rintro _ ⟨x,rfl⟩
      exact ⟨step.old x,congrArg g (l x)⟩
  | @attach _ _ _ _ k q _ a step _ _ ih =>
    obtain ⟨hX,g,hg,eq,sub⟩ := ih fun k h => high k (List.mem_append_left _ h)
    have : ConnectedSpace (Wall k q) := wallConn (high k (by simp))
    obtain ⟨z⟩ := (inferInstance : Nonempty (Wall k q))
    obtain ⟨f,hf,ef⟩ := extendColor step.toPushout hg (g (a z)) (fun t =>
      (hg.comp step.foot.2.2.1.continuous).image_eq_of_connectedComponent_eq t z (constCC _ _))
    refine ⟨compactPushout step.toPushout,f,hf,fun x => (ef _).trans (eq x),sub.trans ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨step.old x,ef x⟩

variable {W Z : Body.{u} (d+1)} {L M : Closed.{u} d} {F : Face W L} {G : Face Z M}

lemma extensionColor {G : Face Z L} {f : W.X → Z.X} (e : Extension F G f)
    [CompactSpace W.X] {c : W.X → Bool} (hc : Continuous c) :
    ∃ g : Z.X → Bool, Continuous g ∧ ∀ x, g (f x) = c x := by
  cases e with
  | skip => exact ⟨c,hc,fun _ => rfl⟩
  | strip _ s _ _ =>
    obtain ⟨_,r,hr,l⟩ := layerRetraction s
    exact ⟨c ∘ r,hc.comp hr,fun x => congrArg c (l x)⟩

lemma batchColor {f : W.X → Z.X} {ms : List (Mark L Z k q)} (e : Batch F k q G f ms)
    [CompactSpace W.X] {c : W.X → Bool} (hc : Continuous c)
    (mono : ∀ m ∈ ms, ∃ b, ∀ p, c (F.map (m.1.a p)) = b) :
    CompactSpace Z.X ∧ ∃ g : Z.X → Bool, Continuous g ∧ ∀ x, g (f x) = c x := by
  induction e with
  | start _ f hf _ =>
    obtain ⟨hf,r,hr,l,s⟩ := hf
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
    have cr : Continuous r := continuous_iff_continuousAt.mpr fun x => (hr x).1
    exact ⟨s.surjective.compactSpace cf,c ∘ r,hc.comp cr,fun x => congrArg c (l x)⟩
  | add _ a b step transport _ _ ih =>
    obtain ⟨hX,g,hg,eq⟩ := ih fun m hm =>
      mono (m.1,step.glue.old ∘ m.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
    obtain ⟨v,hv⟩ := mono _ List.mem_cons_self
    obtain ⟨h,hh,he⟩ := extendColor step.glue.toPushout hg v (fun p =>
      (congrArg g (congrFun transport p)).trans ((eq _).trans (hv p)))
    exact ⟨compactPushout step.glue.toPushout,h,hh,fun x => (he _).trans (eq x)⟩

lemma birthColor {f : W.X → Z.X} {ms : List (Mark L Z 0 (d+1))}
    (e : Batch F 0 (d+1) G f ms) (ne : ms ≠ []) :
    ∃ c : Z.X → Bool, Continuous c ∧ (∀ x, c (f x) = false) ∧
      ∃ m rest, ms = m :: rest ∧ ∀ x, c x = true ↔ x ∈ range m.2 := by
  classical
  cases e with
  | start => contradiction
  | @add X N H g ls prev Y M J a b step transport apart locality =>
    let c := fun x => decide (x ∈ range step.glue.block)
    have old (x) : c (step.glue.old x) = false := by
      apply decide_eq_false
      rintro ⟨p,h⟩
      obtain ⟨z,_,_⟩ := (step.glue.meet x p).mp h.symm
      have hz := z.1.property
      rw [Subsingleton.elim z.1.val 0,norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨c,step.glue.quotientMap.continuous_iff.mpr ?_,fun _ => old _,_,
      _,rfl,fun x => decide_eq_true_iff⟩
    have eq : c ∘ Sum.elim step.glue.old step.glue.block = Sum.isRight := by
      funext t
      cases t with
      | inl x => exact old x
      | inr p => exact decide_eq_true (show step.glue.block p ∈ range step.glue.block from ⟨p,rfl⟩)
    rw [eq]
    exact continuous_isRight

/-- Color the last ball separately, extending its color through the strip. -/
def LastBall (P : HandleLayer F G 0 (d+1)) (c : Z.X → Bool) : Prop :=
  Continuous c ∧ (∀ x, c (P.old x) = false) ∧
    ∃ m rest, P.marks = m :: rest ∧ ∀ x, c (P.afterStrip x) = true ↔ x ∈ range m.2

lemma lastBallColor [CompactSpace W.X] (P : HandleLayer F G 0 (d+1)) (ne : P.marks ≠ []) :
    ∃ c, LastBall P c := by
  obtain ⟨g,hg,old,m,rest,hm,col⟩ := birthColor P.handles ne
  have hc : CompactSpace P.cut.X :=
    (batchColor P.handles (continuous_const (y := false)) (fun _ _ => ⟨false,fun _ => rfl⟩)).1
  obtain ⟨c,hc,eq⟩ := extensionColor P.extension hg
  refine ⟨c,hc,fun x => (eq _).trans (old x),m,rest,hm,fun x => ?_⟩
  rw [eq,col]

def Crossing (P : Reorder.Ordered D ks) (c : P.middle.W.X → Bool)
    (a : Framing P.afterBirths 1 d) : Prop :=
  ∃ p q, c (P.middle.outgoing.map (a.a p)) ≠ c (P.middle.outgoing.map (a.a q))

/-- If no tube crosses, the coloring survives to the final cobordism,
where it separates a point of the last ball from the entire incoming end. -/
theorem crossing (P : Reorder.Ordered D ks)
    (meets : ∀ x : C.W.X, ∃ a : A.X, C.incoming.map a ∈ connectedComponent x)
    {c : P.middle.W.X → Bool} (hc : LastBall P.births c) :
    ∃ m ∈ P.ones.marks, Crossing P c m.1 := by
  by_contra! h
  obtain ⟨cont,old,m,_,_,ball⟩ := hc
  have compact := P.middle.compact
  have uniform : ∀ t ∈ P.ones.marks, ∃ b, ∀ p, c (P.middle.outgoing.map (t.1.a p)) = b := by
    intro t ht
    let z : Wall 1 d := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
    exact ⟨_,fun p => not_not.mp (fun hn => h t ht ⟨p,z,hn⟩)⟩
  obtain ⟨hZ,g,hg,eg⟩ := batchColor P.ones.handles cont uniform
  obtain ⟨l,hl,el⟩ := extensionColor P.ones.extension hg
  have same (x) : l (P.ones.old x) = c x := (el _).trans (eg x)
  have hlow := P.low.compact
  obtain ⟨hcut,k,hk,ek,sub⟩ := higherColor P.rest (fun _ h => of_decide_eq_true
    (List.mem_filter.mp h).2) hl
  obtain ⟨_,r,hr,left⟩ := layerRetraction P.last
  have final : Continuous (k ∘ r) := hk.comp hr
  let z : Handle 0 (d+1) := (⟨0,by simp⟩,⟨0,by simp⟩)
  have hit : true ∈ range l :=
    ⟨_,(same _).trans ((ball (m.2 z)).mpr ⟨z,rfl⟩)⟩
  obtain ⟨x,hx⟩ := sub hit
  obtain ⟨a,ha⟩ := meets (P.last.old x)
  have eq := final.image_eq_of_connectedComponent_eq _ _ (connectedComponent_eq ha)
  obtain ⟨s,δ,_,hδ,_,_,strip⟩ := P.left
  have base : P.last.old (P.j (a,0)) = C.incoming.map a :=
    (strip a 0 ⟨0,le_rfl,D.left.pos⟩ hδ.le (by simp)).trans (D.left.base a)
  rw [← base,Function.comp_apply,Function.comp_apply,left _,left _,hx,ek,
    Function.comp_apply,Function.comp_apply,same,old] at eq
  contradiction

/-- It suffices to shorten by one birth at a time. Reordering can be
reapplied to the new presentation, so the other feet need not stay ordered. -/
def Shortening : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} {D : Collared C}
    {ks : List ℕ} (P : Reorder.Ordered D ks), 1 ≤ d →
    ∀ c, LastBall P.births c → ∀ t ∈ P.ones.marks, Crossing P c t.1 →
      ∃ js, relativePresentation D js ∧ js.count 0 < ks.count 0

theorem reduction (order : Reorder.reorderType.{u}) (height : TraceMorse.heightType.{u})
    (shorten : Shortening.{u}) : Contracts.relativeMorseWithoutMinimaType.{u} := by
  classical
  intro d A B C hd meets
  obtain ⟨l,r,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  let D : Collared C := ⟨l,r⟩
  obtain ⟨ks,hks⟩ := Decomposition.finiteRelative D
  suffices ∃ js, relativePresentation D js ∧ 0 ∉ js by
    obtain ⟨js,hj,pos⟩ := this
    exact ofPresentation height hj pos
  induction ks using WellFounded.induction (measure (fun js : List ℕ => js.count 0)).wf with
  | h ks ih =>
    by_cases hz : 0 ∈ ks
    · obtain ⟨P⟩ := (order D ks hd hks).1
      have ne : P.births.marks ≠ [] := by
        intro he
        have h := P.birthCount
        rw [he,List.length_nil] at h
        exact (List.count_pos_iff.mpr hz).ne h
      have := P.initial.compact
      obtain ⟨c,hc⟩ := lastBallColor P.births ne
      obtain ⟨t,ht,cross⟩ := crossing P meets hc
      obtain ⟨js,hj,lt⟩ := shorten P hd c hc t ht cross
      exact ih js lt hj
    · exact ⟨ks,hks,hz⟩

/-- Replay the entire suffix of a presentation after changing the marking.
The two markings only need to coincide on the protected part and any
additional points where agreement is to be retained. -/
lemma replay {I : Type u} {U : Body.{u} n} {bottom S : Set I}
    {i : I → X.X} {j : I → Y.X} {i' : I → X.X} {b : I → U.X} {js : List ℕ}
    (tail : Presentation bottom X i ks Y j)
    (firstPart : Presentation bottom U b js X i') (sub : bottom ⊆ S) (eq : EqOn i' i S) :
    ∃ j', Nonempty (Presentation bottom U b (js ++ ks) Y j') ∧ EqOn j' j S := by
  induction tail with
  | start => exact ⟨_,by rw [List.append_nil]; exact ⟨firstPart⟩,eq⟩
  | rename _ f hf ih =>
    obtain ⟨l,⟨p⟩,hl⟩ := ih
    exact ⟨_,⟨p.rename f hf⟩,fun x hx => congrArg f (hl hx)⟩
  | collar _ step away ih =>
    obtain ⟨l,⟨p⟩,hl⟩ := ih
    rw [← (hl.mono sub).image_eq] at away
    exact ⟨_,⟨p.collar step away⟩,fun x hx => congrArg step.old (hl hx)⟩
  | attach _ step away fixed ih =>
    obtain ⟨l,⟨p⟩,hl⟩ := ih
    have e := hl.comp_left (g := step.old)
    rw [← (hl.mono sub).image_eq] at away
    rw [← (e.mono sub).image_eq] at fixed
    rw [← List.append_assoc]
    exact ⟨_,⟨p.attach step away fixed⟩,e⟩

/-- A uniform initial strip maps into any open neighborhood of the base. -/
lemma initialStrip {j : A.X × unitInterval → W.X} (hj : Continuous j)
    {U : Set W.X} (ho : IsOpen U) (h : ∀ a, j (a,0) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a (t : unitInterval), t.val ≤ δ → j (a,t) ∈ U := by
  have := A.closed.1
  have sub : (univ : Set A.X) ×ˢ ({0} : Set unitInterval) ⊆ j ⁻¹' U := by
    rintro ⟨a,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact h a
  obtain ⟨_,V,_,hV,allA,hz,hs⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage hj) sub
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
  have ht : (0 : ℝ) ∈ T := hz (mem_singleton 0)
  obtain ⟨b,hb,hbt⟩ : ∃ b, 0 < b ∧ Ico 0 b ⊆ T :=
    exists_Ico_subset_of_mem_nhds (hT.mem_nhds ht) ⟨1,zero_lt_one⟩
  exact ⟨b/2,half_pos hb,fun a t ht => hs ⟨allA (mem_univ a),
    hbt ⟨t.property.1,ht.trans_lt (half_lt_self hb)⟩⟩⟩

/-- Cancel a consecutive birth and tube, retaining a presentation with
the same final body and agreement throughout a uniform initial strip. -/
theorem cancelPair {N : Closed.{u} d} {C₀ : Cobordism A L} {C₁ : Cobordism A M}
    {C₂ : Cobordism A N} (hd : 0 < d) (J : Collared C₀)
    {z : Framing L 0 (d+1)} (birth : Step C₀.outgoing C₁.outgoing z)
    {a : Framing M 1 d} (tube : Step C₁.outgoing C₂.outgoing a)
    (h₁ : birth.glue.old ∘ C₀.incoming.map = C₁.incoming.map)
    (h₂ : tube.glue.old ∘ C₁.incoming.map = C₂.incoming.map)
    (feet : ∃ i : Sphere 1, ∀ p, C₁.outgoing.map (a.a p) ∈
      (@ite (Set C₁.W.X) (p.1 = i) (Classical.propDecidable _)
        (range birth.glue.block) (range birth.glue.old)))
    {b : A.X × unitInterval → W.X} {j : A.X × unitInterval → C₀.W.X}
    {l : A.X × unitInterval → Z.X} {js : List ℕ}
    (pre : Presentation {p | p.2 = 0} W b js C₀.W j)
    (hj : Continuous j) (base : ∀ x, j (x,0) = C₀.incoming.map x)
    (tail : Presentation {p | p.2 = 0} C₂.W
      (tube.glue.old ∘ birth.glue.old ∘ j) ks Z l) :
    ∃ l' δ, 0 < (δ : ℝ) ∧ Nonempty (Presentation {p | p.2 = 0} W b (js ++ ks) Z l') ∧
      ∀ x (t : unitInterval), t.val ≤ δ → l' (x,t) = l (x,t) := by
  obtain ⟨f,_,⟨hf,g,hg,left,right⟩,_,_,⟨ε,hε,fix⟩,_⟩ :=
    BallTube.cancel hd J birth tube h₁ h₂ feet
  have dg : IsDiffeomorphism C₀.W.smooth C₂.W.smooth g := ⟨hg,f,hf,right,left⟩
  let S : Set (A.X × Ico (0:ℝ) J.left.width) := {p | p.2.val < ε}
  have op : IsOpen S := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨δ,hδ,small⟩ := initialStrip hj (J.left.product.1.isOpenMap S op)
    (fun x => ⟨(x,⟨0,le_rfl,J.left.pos⟩),hε,(J.left.base x).trans (base x).symm⟩)
  have eq : EqOn (g ∘ j) (tube.glue.old ∘ birth.glue.old ∘ j) {p | p.2.val ≤ δ} := by
    rintro ⟨x,t⟩ ht
    obtain ⟨⟨y,s⟩,hs,he⟩ := small x t ht
    simp only [Function.comp_apply, ← he]
    exact (congrArg g (fix y s hs).symm).trans (left _)
  obtain ⟨l',p,el⟩ := replay tail (pre.rename g dg)
    (by intro p hp; change p.2 = 0 at hp; change p.2.val ≤ δ; rw [hp]; exact hδ.le) eq
  exact ⟨l',δ,hδ,p,fun x t ht => el (show (x,t) ∈ _ from ht)⟩


lemma spherePair (i j : Sphere 1) (ne : i ≠ j) (k : Sphere 1) : k = i ∨ k = j := by
  have inj : Function.Injective (fun t : Sphere 1 => t.val 0) := by
    intro x y h
    exact Subtype.ext (PiLp.ext fun a => by rw [Subsingleton.elim a 0]; exact h)
  have signs (x : Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
    simpa [EuclideanSpace.norm_eq,Real.norm_eq_abs] using x.property
  have h : i.val 0 ≠ j.val 0 := fun e => ne (inj e)
  suffices k.val 0 = i.val 0 ∨ k.val 0 = j.val 0 from this.imp (@inj k i) (@inj k j)
  rcases signs i with hi|hi <;> rcases signs j with hj|hj <;>
    rcases signs k with hk|hk <;> simp_all

/-- A crossing separates the two full parametrized disks. -/
lemma separateFeet {f : Wall 1 d → Bool} (hf : Continuous f)
    (mixed : ∃ p q, f p ≠ f q) : ∃ i : Sphere 1, ∀ p, f p = true ↔ p.1 = i := by
  have := diskConn d
  have same (x y : Wall 1 d) (h : x.1 = y.1) : f x = f y := by
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change i = j at h
    subst j
    exact (hf.comp (continuous_const.prodMk continuous_id)).image_eq_of_connectedComponent_eq
      x y (constCC x y)
  obtain ⟨x,y,h⟩ := mixed
  obtain ⟨p,q,hp,hq⟩ : ∃ p q, f p = true ∧ f q = false := by
    cases hx : f x <;> cases hy : f y
    · exact (h (hx.trans hy.symm)).elim
    · exact ⟨y,x,hy,hx⟩
    · exact ⟨x,y,hx,hy⟩
    · exact (h (hx.trans hy.symm)).elim
  have ne : p.1 ≠ q.1 := by
    intro he
    have e := same p q he
    rw [hp,hq] at e
    contradiction
  refine ⟨p.1,fun t => ⟨fun ht => ?_,fun hi => (same t p hi).trans hp⟩⟩
  rcases spherePair _ _ ne t.1 with he|he
  · exact he
  · rw [same t q he,hq] at ht
    contradiction

lemma crossingFeet (P : Reorder.Ordered D ks) {c : P.middle.W.X → Bool}
    (hc : LastBall P.births c) {a : Framing P.afterBirths 1 d} (cross : Crossing P c a) :
    ∃ i : Sphere 1, ∀ p, c (P.middle.outgoing.map (a.a p)) = true ↔ p.1 = i := by
  have he : Continuous P.middle.outgoing.incl :=
    continuous_iff_continuousAt.mpr fun x => (P.middle.outgoing.embedding.1 x).1
  exact separateFeet (hc.1.comp ((continuous_subtype_val.comp he).comp a.emb.continuous)) cross

/-- Replace the part before the final outgoing strip, preserving its two
collar constraints after restricting the initial strip. -/
theorem restore (P : Reorder.Ordered D ks) {js : List ℕ}
    {l : A.X × unitInterval → P.cut.X} {δ : ℝ} (hδ : 0 < δ)
    (pr : Presentation {p | p.2 = 0} P.initial.W P.cylinder.j js P.cut l)
    (eq : ∀ x (t : unitInterval), t.val ≤ δ → l (x,t) = P.j (x,t)) :
    relativePresentation D js := by
  refine ⟨_,_,_,_,P.last,P.cylinder.product,⟨pr⟩,?_,P.right,?_⟩
  · have he : EqOn l P.j {p | p.2 = 0} := by
      rintro ⟨x,t⟩ ht
      change t = 0 at ht
      subst t
      exact eq x 0 hδ.le
    rw [he.image_eq]
    exact P.apart
  · obtain ⟨r,b,hr,hb,le,lt,strip⟩ := P.left
    refine ⟨r,min b δ,hr,lt_min hb hδ,(min_le_left _ _).trans le,
      (mul_le_mul_of_nonneg_left (min_le_left b δ) hr.le).trans_lt lt,?_⟩
    intro x t s ht hs
    rw [eq x t (le_min_iff.mp ht).2]
    exact strip x t s (le_min_iff.mp ht).1 hs

end JointTopology.NoMinima

namespace JointTopology.NoMinima
open HandleData SurgeryData Set Topology Filter SmoothManifolds C3_1
open private SmoothManifolds.model_inverse_preserves_interior from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
universe u
variable {n d k q : ℕ} {X Y : Body.{u} n}
  {W Z U : Body.{u} (d+1)} {L M N A : Closed.{u} d}
  {F : Face W L} {G : Face Z M} {H : Face U N}

lemma chartPlot {c : ModelData.ModelChart n X.kind X.X}
    (hc : c ∈ X.smooth.smoothStructure.val) {x : X.X} (hx : x ∈ c.source) :
    charts X.smooth _ c.symm (c x) := by
  have ht := c.map_source hx
  apply (DGlue.testChart X.smooth hc _ _ _ (c.map_target ht)).mpr
  exact ⟨c.symm.continuousAt ht,univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,
    (c.open_target.eventually_mem ht).mono fun _ h => congrArg Subtype.val (c.right_inv h).symm⟩

/-- A plot equivalence whose image contains a neighborhood of the marked
point preserves its boundary status in the forward direction. -/
lemma boundaryForward {f : X.X → Y.X} (hf : IsEmbedding f) {x : X.X}
    (h : matchesAt (charts X.smooth) (charts Y.smooth) f x)
    (ho : range f ∈ 𝓝 (f x)) (hx : x ∈ boundary X.smooth) :
    f x ∈ boundary Y.smooth := by
  obtain ⟨c,hc,cx⟩ := X.smooth.smoothStructure.property.1.1 x
  obtain ⟨e,he,ey⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  have et := e.map_source ey
  have hy := chartPlot (X := Y) he ey
  obtain ⟨g,cg,eg⟩ := BallTube.SignedCorrection.germLift hf hy.1 (by rw [e.left_inv ey]; exact ho)
  have gx : g (e (f x)) = x := hf.injective (eg.eq_of_nhds.trans (e.left_inv ey))
  have pg := (h _ _ g _ gx).mpr ((DGlue.chartsCongr Y.smooth eg).mpr hy)
  obtain ⟨V,hV,hv,P,hP,ep⟩ := pg.2 c hc (gx.symm ▸ cx)
  have px : P (e (f x)).val = (c x).val :=
    ep.eq_of_nhds.trans (congrArg (fun z => (c z).val) gx)
  have pc := (h _ _ c.symm _ (c.left_inv cx)).mp (chartPlot (X := X) hc cx)
  obtain ⟨T,hT,ht,Q,hQ,eq⟩ := pc.2 e he (by simp only [Function.comp_apply,c.left_inv cx]; exact ey)
  rw [intrinsicBoundary_iff_chart Y.smooth e he _ ey,mem_modelFace_iff_not_mem_interior]
  intro hi
  apply (mem_modelFace_iff_not_mem_interior _).mp
    ((intrinsicBoundary_iff_chart X.smooth c hc x cx).mp hx)
  refine SmoothManifolds.model_inverse_preserves_interior (e (f x)) (c x)
    ((hP.contDiffAt (hV.mem_nhds hv)).differentiableAt (by simp))
    ((hQ.contDiffAt (hT.mem_nhds ht)).differentiableAt (by simp)) px ?_ ?_ hi
  · have tg : Tendsto g (𝓝 (e (f x))) (𝓝 x) := by
      have t := cg.tendsto
      rw [gx] at t
      exact t
    filter_upwards [ep,eg,(c.continuousAt cx |>.tendsto.comp tg).eventually eq,
      tg.eventually (c.open_source.eventually_mem cx),e.open_target.eventually_mem et] with z hp ha hq hz he'
    change P z.val = (c (g z)).val at hp
    change Q (c (g z)).val = (e (f (c.symm (c (g z))))).val at hq
    change f (g z) = e.symm z at ha
    change Q (P z.val) = z.val
    rw [hp,hq,c.left_inv hz,ha,e.right_inv he']
  · filter_upwards [ep] with z hz
    change P z.val = (c (g z)).val at hz
    rw [hz]
    exact (c (g z)).property

def unusedEnd (F : Face W L) : Set W.X := boundary W.smooth \ range F.map

structure Passage (F : Face W L) (G : Face Z M) (f : W.X → Z.X) : Prop where
  emb : IsEmbedding f
  sends : MapsTo f (unusedEnd F) (unusedEnd G)
  plots : ∀ x ∈ unusedEnd F, matchesAt (charts W.smooth) (charts Z.smooth) f x

lemma Passage.comp {f : W.X → Z.X} {g : Z.X → U.X}
    (p : Passage F G f) (r : Passage G H g) : Passage F H (g ∘ f) := by
  refine ⟨r.emb.comp p.emb,r.sends.comp p.sends,?_⟩
  rintro x hx m s b t rfl
  exact (p.plots _ hx m s b t rfl).trans (r.plots _ (p.sends hx) m s (f ∘ b) t rfl)

lemma renamePassage {f : W.X → Z.X} (df : IsDiffeomorphism W.smooth Z.smooth f)
    (rg : range G.map = range (f ∘ F.map)) : Passage F G f := by
  obtain ⟨sf,g,sg,l,r⟩ := df
  let e : MapData.Diffeomorph W.smooth.smoothStructure.val Z.smooth.smoothStructure.val :=
    ⟨⟨f,g,l,r⟩,sf,sg⟩
  let h : W.X ≃ₜ Z.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (sf x).1,
    continuous_iff_continuousAt.mpr fun x => (sg x).1⟩
  refine ⟨h.isEmbedding,fun x hx => ⟨(diffeomorph_boundary_iff _ _ e _).mpr hx.1,?_⟩,?_⟩
  · rw [rg]
    rintro ⟨y,hy⟩
    exact hx.2 ⟨y,l.injective hy⟩
  · intro x _ m s b t _
    refine ⟨DGlue.smoothPlots sf,fun hb => ?_⟩
    have eq : g ∘ f ∘ b = b := funext fun _ => l _
    rw [← eq]
    exact DGlue.smoothPlots sg hb

variable {a : Framing L k q}
open BallTube.SignedCorrection BallTube.Sharp

/-- All points on the boundary axis of the old rim chart lie in the
outgoing face, since that face is clopen and contains the rim. -/
lemma rimAxis (S : Step F G a) (z : Rim k q) (p : leftHalf S.glue.rounding.radius)
    (hp : p.val.1 = 0) : S.glue.rounding.left (z,p) ∈ range F.map := by
  let R := S.glue.rounding
  have hr := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let axis (t : I) : leftHalf R.radius :=
    ⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩
  let j : I → boundary W.smooth :=
    fun t => ⟨R.left (z,axis t),(R.leftFace _).mpr rfl⟩
  have ca : Continuous axis := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have cj : Continuous j :=
    (R.leftProduct.1.continuous.comp (continuous_const.prodMk ca)).subtype_mk _
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let o : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let b : quadrant R.radius := ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩
  have meet : F.incl (a.a (rim z)) = j o := by
    apply Subtype.ext
    apply S.glue.oldEmb.injective
    change S.glue.old ((F.map ∘ a.a) (rim z)) = S.glue.old (R.left (z,axis o))
    exact ((S.glue.meet _ _).mpr ⟨_,rfl,rfl⟩).trans
      ((congrArg S.glue.block (R.center (z,b) rfl).symm).trans
        ((R.blockChart (z,b)).trans (R.oldChart (z,axis o)).symm))
  let t : I := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
  have all := (F.components.preimage cj).eq_univ ⟨o,_,meet⟩
  have mem : t ∈ j ⁻¹' range F.incl := by rw [all]; trivial
  rw [show p = axis t from Subtype.ext (Prod.ext hp rfl)]
  exact ⟨_,congrArg Subtype.val mem.choose_spec⟩

lemma stepAway (S : Step F G a) {x : W.X} (hx : x ∈ unusedEnd F) :
    S.glue.old x ∉ S.glue.rounding.zone := by
  intro h
  let R := S.glue.rounding
  obtain ⟨p,ep⟩ := inZoneChart R h
  have hp := (BallTube.SignedCorrection.leftRange R p).mp ⟨x,ep.symm⟩
  let v : leftHalf R.radius := ⟨p.2.val,p.2.property.1,hp⟩
  have eq : R.left (p.1,v) = x := S.glue.oldEmb.injective ((R.oldChart (p.1,v)).trans ep)
  exact hx.2 (eq ▸ rimAxis S p.1 v ((R.leftFace _).mp (eq.symm ▸ hx.1)))

lemma stepPassage (S : Step F G a) : Passage F G S.glue.old := by
  have plots (x) (hx : x ∈ unusedEnd F) := S.glue.original x (stepAway S hx)
    (fun ⟨p,hp⟩ => hx.2 ⟨a.a p,hp⟩)
  refine ⟨S.glue.oldEmb,?_,plots⟩
  intro x hx
  have off : S.glue.old x ∉ range S.glue.block := by
    rintro ⟨p,hp⟩
    obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp hp.symm
    exact hx.2 ⟨_,hw⟩
  have := HandleBlock.diskCompact k
  have := HandleBlock.diskCompact q
  have := Z.smooth.topologicalManifold.hausdorff
  have near : range S.glue.old ∈ 𝓝 (S.glue.old x) := by
    filter_upwards [(isCompact_range S.glue.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds off]
      with y hy
    obtain ⟨w,rfl⟩ := S.glue.quotientMap.surjective y
    cases w with
    | inl t => exact ⟨t,rfl⟩
    | inr p => exact (hy ⟨p,rfl⟩).elim
  refine ⟨boundaryForward S.glue.oldEmb (plots x hx) near hx.1,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨w,rfl⟩ := S.endMap.quotientMap.surjective y
  cases w with
  | inl t => exact hx.2 ⟨t.val,S.glue.oldEmb.injective ((S.oldEnd t).symm.trans hy)⟩
  | inr p => exact off ⟨free p,(S.newEnd p).symm.trans hy⟩

lemma batchPassage {f : W.X → Z.X} {ms : List (Mark L Z k q)}
    (b : Batch F k q G f ms) : Passage F G f := by
  induction b with
  | start _ _ h r => exact renamePassage h r
  | add _ _ _ s _ _ _ ih => exact ih.comp (stepPassage s)

open Surgery.TraceCharts.Prepared

lemma embeddingParam {A : Closed.{u} d} {i : A.X → W.X} (h : Param A.smooth W.smooth i) :
    IsEmbedding i := by
  have := A.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

lemma extensionPassage {G : Face Z L} {f : W.X → Z.X}
    (b : Extension F G f) [CompactSpace W.X] : Passage F G f := by
  cases b with
  | skip => exact ⟨IsEmbedding.id,fun _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | @strip Y J s bot top =>
    have := L.closed.1
    have := Z.smooth.topologicalManifold.hausdorff
    have e := ((continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).isClosedEmbedding
      s.oldEmb.2.1).isEmbedding
    have plots (x) : matchesAt (charts W.smooth) (charts Z.smooth) s.old x :=
      fun _ _ g t _ => paramPlots (paramEmb s.oldEmb) e g t
    refine ⟨e,?_,fun x _ => plots x⟩
    intro x hx
    have off : s.old x ∉ range s.strip := by
      rintro ⟨⟨y,t⟩,he⟩
      have ht : t = 0 := (s.meet _).mp ⟨x,he.symm⟩
      subst t
      rw [s.bottom,bot] at he
      exact hx.2 ⟨y,e.injective he⟩
    have near : range s.old ∈ 𝓝 (s.old x) := by
      filter_upwards [(isCompact_range s.stripEmb.continuous).isClosed.isOpen_compl.mem_nhds off]
        with y hy
      exact (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial).resolve_left hy
    exact ⟨boundaryForward e (plots x) near hx.1,fun ⟨y,h⟩ => off ⟨(y,1),(top y).trans h⟩⟩

lemma layerPassage (P : HandleLayer F G k q) [CompactSpace W.X] :
    Passage F G P.old := by
  have : CompactSpace P.cut.X :=
    (batchColor P.handles (continuous_const (y := false)) (fun _ _ => ⟨false,fun _ => rfl⟩)).1
  exact (batchPassage P.handles).comp (extensionPassage P.extension)

/-- An intermediate cut is a cobordism. Forward transport gives the
incoming parametrization. Injectivity of the remaining transport and
exhaustion at the final stage exclude any extra boundary components. -/
lemma intermediate {C : Cobordism A L} {E : Cobordism A N}
    {f : C.W.X → Z.X} {g : Z.X → E.W.X} (p : Passage C.outgoing G f)
    (r : Passage G E.outgoing g)
    (base : g ∘ f ∘ C.incoming.map = E.incoming.map) :
    ∃ I : Face Z A, I.map = f ∘ C.incoming.map ∧
      Disjoint (range I.incl) (range G.incl) ∧ range I.incl ∪ range G.incl = univ := by
  have inn (x) : C.incoming.map x ∈ unusedEnd C.outgoing :=
    (show unusedEnd C.outgoing = range C.incoming.map from unused C).symm ▸ mem_range_self x
  have h := faceParam C.incoming
  have e := embeddingParam h
  have u : Param A.smooth Z.smooth (f ∘ C.incoming.map) := by
    apply paramEmb
    apply Decomposition.plotEmbedding (X := A.toBody) (Y := Z) (p.emb.comp e)
    rintro x m s b t rfl
    exact (paramPlots h e b t).trans (p.plots _ (inn _) m s (C.incoming.map ∘ b) t rfl)
  have cov : boundary Z.smooth = range (f ∘ C.incoming.map) ∪ range G.map := by
    ext y
    constructor
    · intro hy
      by_cases hG : y ∈ range G.map
      · exact Or.inr hG
      have hy' := r.sends (show y ∈ unusedEnd G from ⟨hy,hG⟩)
      rw [unusedEnd,unused,← base] at hy'
      obtain ⟨x,hx⟩ := hy'
      exact Or.inl ⟨x,r.emb.injective hx⟩
    · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
      · exact (p.sends (inn x)).1
      · exact (G.incl x).property
  obtain ⟨I,J,hi,hj,sep,all⟩ := makeEnds Z _ _ u (faceParam G)
    (fun x y he => (p.sends (inn x)).2 ⟨y,he.symm⟩) cov
  have eJ : J.incl = G.incl := funext fun x => Subtype.ext (congrFun hj x)
  rw [eJ] at sep all
  exact ⟨I,hi,sep,all⟩

/-- The batch constructors retain the original ordering in reverse, so
their chronological list of indices is constant of length ms.length. -/
lemma batchPresentation {f : W.X → Z.X} {ms : List (Mark L Z k q)}
    (b : Batch F k q G f ms)
    {I : Type u} {bottom : Set I} {i : I → W.X} (hi : MapsTo i bottom (unusedEnd F)) :
    Nonempty (Presentation bottom W i (List.replicate ms.length k) Z (f ∘ i)) := by
  induction b with
  | start G f hf _ => exact ⟨(Presentation.start W i).rename f hf⟩
  | @add X N H g ls prev Y M J a b s _ _ _ ih =>
    obtain ⟨pr⟩ := ih
    have hm := (batchPassage prev).sends.comp hi
    have ha : Disjoint ((g ∘ i) '' bottom) (range (H.map ∘ b.a)) := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨p,hp⟩
      exact (hm hx).2 ⟨_,hp⟩
    have hz : Disjoint ((s.glue.old ∘ g ∘ i) '' bottom) s.glue.rounding.zone := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩
      exact stepAway s (hm hx)
    rw [List.length_cons,List.length_map,List.replicate_succ']
    exact ⟨pr.attach s.glue ha hz⟩

lemma extensionPresentation {G : Face Z L} {f : W.X → Z.X} (b : Extension F G f)
    {I : Type u} {bottom : Set I} {i : I → W.X} (hi : MapsTo i bottom (unusedEnd F)) :
    Nonempty (Presentation bottom W i [] Z (f ∘ i)) := by
  cases b with
  | skip => exact ⟨Presentation.start W i⟩
  | strip _ s bot _ =>
    refine ⟨(Presentation.start W i).collar s ?_⟩
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy⟩
    exact (hi hx).2 ⟨y,(bot y).symm.trans hy⟩

/-- A change of presentation with exact agreement on the bottom suffices
for the entire remaining batch. -/
lemma appendExact {I : Type u} {bottom : Set I} {i : I → W.X} {j : I → Z.X}
    {l : I → U.X} {ks js : List ℕ}
    (p : Presentation bottom W i ks Z j) (r : Presentation bottom Z j js U l) :
    Nonempty (Presentation bottom W i (ks ++ js) U l) := by
  obtain ⟨y,h,eq⟩ := replay r p (subset_univ _) (fun _ _ => rfl)
  rw [show l = y from funext fun x => (eq (mem_univ x)).symm]
  exact h

lemma layerPresentation (P : HandleLayer F G k q)
    {I : Type u} {bottom : Set I} {i : I → W.X} (hi : MapsTo i bottom (unusedEnd F)) :
    Nonempty (Presentation bottom W i (List.replicate P.marks.length k) Z (P.old ∘ i)) := by
  obtain ⟨b⟩ := batchPresentation P.handles hi
  obtain ⟨e⟩ := extensionPresentation P.extension ((batchPassage P.handles).sends.comp hi)
  simpa only [List.append_nil,HandleLayer.old,Function.comp_assoc] using appendExact b e

/-- A shorter prefix ending in the same body. Only the incoming germ
is prescribed, so this invariant survives every later attachment. -/
def Reduced {A : Closed.{u} d} (i : A.X × unitInterval → W.X) (count : ℕ)
    (Z : Body.{u} (d+1)) (j : A.X × unitInterval → Z.X) : Prop :=
  ∃ (js : List ℕ) (l : A.X × unitInterval → Z.X) (δ : ℝ), js.count 0 < count ∧ 0 < δ ∧
    Nonempty (Presentation {p | p.2 = 0} W i js Z l) ∧
    ∀ x (t : unitInterval), t.val ≤ δ → l (x,t) = j (x,t)

lemma Reduced.extend {i : A.X × unitInterval → W.X} {count : ℕ}
    {j : A.X × unitInterval → Z.X} {l : A.X × unitInterval → U.X} {ks : List ℕ}
    (r : Reduced (A := A) i count Z j)
    (tail : Presentation {p | p.2 = 0} Z j ks U l) (pos : 0 ∉ ks) :
    Reduced (A := A) i count U l := by
  obtain ⟨js,b,δ,lt,hδ,⟨p⟩,eq⟩ := r
  have sub : {p : A.X × unitInterval | p.2 = 0} ⊆ {p | p.2.val ≤ δ} := by
    rintro ⟨x,t⟩ h
    change t = 0 at h
    subst t
    exact hδ.le
  obtain ⟨l',pr,el⟩ := replay tail p sub (fun ⟨x,t⟩ ht => eq x t ht)
  refine ⟨js ++ ks,l',δ,?_,hδ,pr,fun x t ht => el (show (x,t) ∈ _ from ht)⟩
  rwa [List.count_append,List.count_eq_zero_of_not_mem pos,Nat.add_zero]

variable {B : Closed.{u} d} {C : Cobordism A B} {D : Collared C} {ks : List ℕ}

lemma reducedLow (P : Reorder.Ordered D ks)
    (h : Reduced (A := A) P.cylinder.j (ks.count 0) P.low.W
      (P.ones.old ∘ P.births.old ∘ P.cylinder.j)) :
    ∃ js, relativePresentation D js ∧ js.count 0 < ks.count 0 := by
  obtain ⟨js,l,δ,lt,pos,⟨pr⟩,eq⟩ := h.extend P.rest (by simp)
  exact ⟨js,restore P pos pr eq,lt⟩

lemma disjointTransport {f : W.X → Z.X} (ef : Function.Injective f)
    {a b : Framing L 1 d} {a' b' : Framing M 1 d}
    (ha : G.map ∘ a'.a = f ∘ F.map ∘ a.a)
    (hb : G.map ∘ b'.a = f ∘ F.map ∘ b.a)
    (apart : Disjoint (range a.a) (range b.a)) : Disjoint (range a'.a) (range b'.a) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have eq := (congrFun hb y).symm.trans ((congrArg G.map hy).trans (congrFun ha x))
  exact disjoint_left.mp apart (mem_range_self x) ⟨y,(faceParam F).inj (ef eq)⟩

/-- Carry the *entire* unused attaching map to the current level. -/
lemma pendingFoot {f : W.X → Z.X} {ms : List (Mark L Z 1 d)}
    (b : Batch F 1 d G f ms) (a : Framing L 1 d)
    (away : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a)) :
    ∃ a' : Framing M 1 d, G.map ∘ a'.a = f ∘ F.map ∘ a.a := by
  induction b with
  | start G f df rg =>
    have ex (p) : ∃ y, G.map y = f (F.map (a.a p)) := by
      change f (F.map (a.a p)) ∈ range G.map
      rw [rg]
      exact ⟨_,rfl⟩
    choose i hi using ex
    have eq : G.map ∘ i = f ∘ F.map ∘ a.a := funext hi
    have eG := embeddingParam (faceParam G)
    have eF := embeddingParam (faceParam F)
    have emb : IsEmbedding i := eG.of_comp_iff.mp (by
      rw [eq]; exact (renamePassage df rg).emb.comp (eF.comp a.emb))
    refine ⟨⟨a.dim,i,emb,?_⟩,eq⟩
    rintro p m s u t rfl
    have ij : G.map ∘ i ∘ u = f ∘ F.map ∘ a.a ∘ u := funext fun _ => hi _
    obtain ⟨sf,g,sg,l,_⟩ := df
    refine ((a.smooth _ m s u t rfl).trans (paramPlots (faceParam F) eF (a.a ∘ u) t)).trans
      (Iff.trans ?_ (paramPlots (faceParam G) eG (i ∘ u) t).symm)
    rw [ij]
    refine ⟨DGlue.smoothPlots sf,fun h => ?_⟩
    have h' := DGlue.smoothPlots sg h
    simpa only [Function.comp_def,l _] using h'
  | @add X N H g ls prev Y J K b b' step tr _ _ ih =>
    obtain ⟨c,hc⟩ := ih fun m hm => away (m.1,step.glue.old ∘ m.2)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
    have di := disjointTransport (batchPassage prev).emb.injective hc tr
      (away _ List.mem_cons_self)
    let i : Wall 1 d → complement b' := fun p =>
      ⟨c.a p,fun ⟨w,_,hw⟩ => disjoint_left.mp di (mem_range_self p) ⟨w,hw⟩⟩
    have ei : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp c.emb
    refine ⟨⟨a.dim,step.endMap.keep ∘ i,step.endMap.kept.comp ei,?_⟩,?_⟩
    · rintro p m s u t rfl
      exact (c.smooth _ m s u t rfl).trans (step.endMap.keepSmooth _ m s (i ∘ u) t rfl)
    · exact funext fun p => (step.oldEnd (i p)).trans (congrArg step.glue.old (congrFun hc p))

lemma onePresentation {a : Framing L 1 d} (s : Step F G a)
    {I : Type u} {bottom : Set I} {i : I → W.X} (hi : MapsTo i bottom (unusedEnd F)) :
    Nonempty (Presentation bottom W i [1] Z (s.glue.old ∘ i)) := by
  refine ⟨(Presentation.start W i).attach s.glue ?_ ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨p,hp⟩
    exact (hi hx).2 ⟨_,hp⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩
    exact stepAway s (hi hx)

lemma inUnused {C : Cobordism A L} {i : A.X × unitInterval → C.W.X}
    (hi : ∀ x, i (x,0) = C.incoming.map x) :
    MapsTo i {p | p.2 = 0} (unusedEnd C.outgoing) := by
  rw [unusedEnd,unused]
  rintro ⟨x,t⟩ ht
  change t = 0 at ht
  subst t
  exact ⟨x,(hi x).symm⟩

lemma Reduced.congr {i : A.X × unitInterval → W.X} {count : ℕ}
    {j l : A.X × unitInterval → Z.X}
    (r : Reduced (A := A) i count Z j) {δ : ℝ} (pos : 0 < δ)
    (eq : ∀ x (t : unitInterval), t.val ≤ δ → j (x,t) = l (x,t)) :
    Reduced (A := A) i count Z l := by
  obtain ⟨js,b,ε,lt,hε,p,e⟩ := r
  exact ⟨js,b,min ε δ,lt,lt_min hε pos,p,fun x t h =>
    (e x t (le_min_iff.mp h).1).trans (eq x t (le_min_iff.mp h).2)⟩

/-- The body and outgoing face are fixed by a batch index. -/
structure Stage (A : Closed.{u} d) (F : Face W L) where
  compact : CompactSpace W.X
  incoming : Face W A
  separate : Disjoint (range incoming.incl) (range F.incl)
  cover : range incoming.incl ∪ range F.incl = univ

def Stage.cob (r : Stage A F) : Cobordism A L :=
  ⟨W,r.compact,r.incoming,F,r.separate,r.cover⟩

def asStage (C : Cobordism A L) : Stage A C.outgoing :=
  ⟨C.compact,C.incoming,C.separate,C.cover⟩

lemma cutStage (c : Stage A F) (e : Stage A H) {f : W.X → Z.X} {g : Z.X → U.X}
    (p : Passage F G f) (r : Passage G H g) (compact : CompactSpace Z.X)
    (base : g ∘ f ∘ c.incoming.map = e.incoming.map) :
    ∃ t : Stage A G, f ∘ c.incoming.map = t.incoming.map := by
  obtain ⟨I,hi,sep,cov⟩ := intermediate (C := c.cob) (E := e.cob) p r base
  exact ⟨⟨compact,I,sep,cov⟩,hi.symm⟩

/-- The comparison needed when applying interchange to two already
installed disjoint tubes. Only an incoming germ is retained. -/
def PairComparison : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {A L B N : Closed.{u} d} {C : Cobordism A L}
    {E : Cobordism A B} {J : Cobordism A N} {a b : Framing L 1 d},
    Disjoint (range a.a) (range b.a) → ∀ {f g h f' g' h'},
    Reorder.PairOrder (C := C) (E := E) a b f g h →
    Reorder.PairOrder (C := C) (E := J) a b f' g' h' →
    ∃ (u : E.W.X → J.W.X) (V : Set C.W.X), IsDiffeomorphism E.W.smooth J.W.smooth u ∧
      IsOpen V ∧ range C.incoming.map ⊆ V ∧ EqOn (u ∘ f) f' V

/-- Use the common two-handle model, cancelling its first tube by the
induction hypothesis and retaining its second tube in the new suffix. -/
lemma swapReduced (swap : Reorder.interchangeType.{u}) (comparePair : PairComparison.{u})
    (hd : 1 ≤ d) {C : Cobordism A L} {E : Cobordism A N}
    {a b : Framing L 1 d} (apart : Disjoint (range a.a) (range b.a))
    {f g h} (pair : Reorder.PairOrder (C := C) (E := E) a b f g h)
    {i : A.X × unitInterval → W.X} {count : ℕ} {j : A.X × unitInterval → C.W.X}
    (cj : Continuous j) (hj : ∀ x, j (x,0) = C.incoming.map x)
    (first : ∀ {T : Closed.{u} d} (D : Cobordism A T) (s : Step C.outgoing D.outgoing b),
      s.glue.old ∘ C.incoming.map = D.incoming.map →
      Reduced (A := A) i count D.W (s.glue.old ∘ j)) :
    Reduced (A := A) i count E.W (f ∘ j) := by
  obtain ⟨l,r,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨B,J,_,p,q,v,orig,rev,_⟩ := swap (C := C) ⟨l,r⟩ a b apart
  obtain ⟨u,V,du,op,sub,agree⟩ := comparePair hd apart orig pair
  obtain ⟨T,D,s,a',t,hs,_,_,ep,_,_⟩ := rev
  obtain ⟨δ,hδ,small⟩ := initialStrip cj op (fun x => sub ⟨x,(hj x).symm⟩)
  have base (x) : (s.glue.old ∘ j) (x,0) = D.incoming.map x := by
    rw [Function.comp_apply,hj]; exact congrFun hs x
  obtain ⟨pr⟩ := onePresentation t (inUnused (C := D) base)
  apply ((first D s hs).extend (pr.rename u du) (by simp)).congr hδ
  intro x w hw
  rw [ep] at agree
  exact agree (small x w hw)

variable {V : Body.{u} (d+1)}

/-- Move a pending disjoint tube backwards through an arbitrary batch.
At each induction step only one new foot must be recovered. -/
lemma pendingReduced (swap : Reorder.interchangeType.{u}) (comparePair : PairComparison.{u})
    (hd : 1 ≤ d) (c : Stage A F) {i : A.X × unitInterval → V.X} {count : ℕ}
    {j : A.X × unitInterval → W.X} (cj : Continuous j)
    (hj : ∀ x, j (x,0) = c.incoming.map x) (a : Framing L 1 d)
    (front : ∀ {Y R} {J : Face Y R} {f : W.X → Y.X},
      IsDiffeomorphism W.smooth Y.smooth f → range J.map = range (f ∘ F.map) →
      ∀ {T B} {K : Face T B} (e : Stage A K) {b : Framing R 1 d} (s : Step J K b),
      J.map ∘ b.a = f ∘ F.map ∘ a.a →
      s.glue.old ∘ f ∘ c.incoming.map = e.incoming.map →
      Reduced (A := A) i count T (s.glue.old ∘ f ∘ j))
    {f : W.X → Z.X} {ms : List (Mark L Z 1 d)} (b : Batch F 1 d G f ms)
    (away : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a))
    (e : Stage A H) {a' : Framing M 1 d} (t : Step G H a')
    (tr : G.map ∘ a'.a = f ∘ F.map ∘ a.a)
    (base : t.glue.old ∘ f ∘ c.incoming.map = e.incoming.map) :
    Reduced (A := A) i count U (t.glue.old ∘ f ∘ j) := by
  induction b generalizing U N with
  | start _ _ df rg => exact front df rg e t tr base
  | @add X P I g ls prev Y Q J b b' s hb _ _ ih =>
    have small : ∀ m ∈ ls, Disjoint (range a.a) (range m.1.a) :=
      fun m hm => away (m.1,s.glue.old ∘ m.2)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
    obtain ⟨w,hw⟩ := pendingFoot prev a small
    have apart := (disjointTransport (batchPassage prev).emb.injective hw hb
      (away _ List.mem_cons_self)).symm
    have := c.compact
    have cx : CompactSpace X.X := (batchColor prev (continuous_const (y := false))
      (fun _ _ => ⟨false,fun _ => rfl⟩)).1
    obtain ⟨m,hm⟩ := cutStage c e (batchPassage prev)
      ((stepPassage s).comp (stepPassage t)) cx base
    have cy := compactPushout s.glue.toPushout
    have bs : t.glue.old ∘ s.glue.old ∘ m.incoming.map = e.incoming.map := by
      rw [← hm]; exact base
    obtain ⟨n,hn⟩ := cutStage m e (stepPassage s) (stepPassage t) cy bs
    have bt : t.glue.old ∘ n.incoming.map = e.incoming.map := by rw [← hn]; exact bs
    have ht : J.map ∘ a'.a = s.glue.old ∘ I.map ∘ w.a := by
      rw [tr,hw]; rfl
    have pair : Reorder.PairOrder (C := m.cob) (E := e.cob) b' w
        (t.glue.old ∘ s.glue.old) (t.glue.old ∘ s.glue.block) t.glue.block :=
      ⟨Q,n.cob,s,a',t,hn,bt,ht,rfl,rfl,rfl⟩
    refine swapReduced swap comparePair hd apart pair (j := g ∘ j)
      ((batchPassage prev).emb.continuous.comp cj) ?_ ?_
    · intro x
      exact (congrArg g (hj x)).trans (congrFun hm x)
    · intro R D z hz
      apply ih small (asStage D) z hw
      rw [hm]
      exact hz

/-- After passing through the optional strip and the change of coordinates
at the start of the next batch, the isolated component is still a birth.
The pre-birth part is unchanged. -/
def BirthTransfer : Prop :=
  ∀ {d : ℕ} {A L M N : Closed.{u} d} {C : Cobordism A L} {E : Cobordism A M}
    {J : Cobordism A N} {z : Framing L 0 (d+1)} (s : Step C.outgoing E.outgoing z),
    s.glue.old ∘ C.incoming.map = E.incoming.map →
    ∀ {Y : Body.{u} (d+1)} {G : Face Y M} {g : E.W.X → Y.X}, Extension E.outgoing G g →
    ∀ {f : Y.X → J.W.X}, IsDiffeomorphism Y.smooth J.W.smooth f →
    range J.outgoing.map = range (f ∘ G.map) →
    f ∘ g ∘ E.incoming.map = J.incoming.map →
    ∃ (t : Step C.outgoing J.outgoing z) (V : Set C.W.X),
      IsOpen V ∧ range C.incoming.map ⊆ V ∧ EqOn t.glue.old (f ∘ g ∘ s.glue.old) V ∧
      ∀ c : Y.X → Bool, Continuous c →
        (∀ x, c (g x) = true ↔ x ∈ range s.glue.block) →
        ∀ y, f y ∈ range J.outgoing.map → (f y ∈ range t.glue.block ↔ c y = true)

lemma batchReduced (swap : Reorder.interchangeType.{u}) (comparePair : PairComparison.{u})
    (hd : 1 ≤ d) (c : Stage A F) {i : A.X × unitInterval → V.X} {count : ℕ}
    {j : A.X × unitInterval → W.X} (cj : Continuous j)
    (hj : ∀ x, j (x,0) = c.incoming.map x) (a : Framing L 1 d)
    (front : ∀ {Y R} {J : Face Y R} {f : W.X → Y.X},
      IsDiffeomorphism W.smooth Y.smooth f → range J.map = range (f ∘ F.map) →
      ∀ {T B} {K : Face T B} (e : Stage A K) {b : Framing R 1 d} (s : Step J K b),
      J.map ∘ b.a = f ∘ F.map ∘ a.a →
      s.glue.old ∘ f ∘ c.incoming.map = e.incoming.map →
      Reduced (A := A) i count T (s.glue.old ∘ f ∘ j))
    {f : W.X → Z.X} {ms : List (Mark L Z 1 d)} (b : Batch F 1 d G f ms)
    (hit : ∃ m ∈ ms, m.1 = a)
    (e : Stage A G) (base : f ∘ c.incoming.map = e.incoming.map) :
    Reduced (A := A) i count Z (f ∘ j) := by
  induction b with
  | start => simp at hit
  | @add X P I g ls prev Y Q J b b' s hb apart _ ih =>
    obtain ⟨m,hm,ha⟩ := hit
    rcases List.mem_cons.mp hm with rfl | mem
    · change b = a at ha
      subst b
      exact pendingReduced swap comparePair hd c cj hj a front prev apart e s hb base
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    have := c.compact
    have cx : CompactSpace X.X := (batchColor prev (continuous_const (y := false))
      (fun _ _ => ⟨false,fun _ => rfl⟩)).1
    obtain ⟨m,hm⟩ := cutStage c e (batchPassage prev) (stepPassage s) cx base
    obtain ⟨tail⟩ := onePresentation s ((batchPassage prev).sends.comp (inUnused (C := c.cob) hj))
    exact (ih ⟨w,hw,ha⟩ m hm).extend tail (by simp)

lemma doneBatch (P : Reorder.Ordered D ks)
    (h : ∀ e : Stage A P.ones.outgoing,
      P.ones.beforeStrip ∘ P.middle.incoming.map = e.incoming.map →
      Reduced (A := A) P.cylinder.j (ks.count 0) P.ones.cut
        (P.ones.beforeStrip ∘ P.births.old ∘ P.cylinder.j)) :
    ∃ js, relativePresentation D js ∧ js.count 0 < ks.count 0 := by
  have := P.middle.compact
  have hc : CompactSpace P.ones.cut.X := (batchColor P.ones.handles (continuous_const (y := false))
    (fun _ _ => ⟨false,fun _ => rfl⟩)).1
  obtain ⟨e,he⟩ := cutStage (asStage P.middle) (asStage P.low)
    (batchPassage P.ones.handles) (extensionPassage P.ones.extension) hc P.secondBase
  have base (x) : (P.births.old ∘ P.cylinder.j) (x,0) = P.middle.incoming.map x :=
    (congrArg P.births.old (P.cylinder.base x)).trans (congrFun P.firstBase x)
  obtain ⟨tail⟩ := extensionPresentation P.ones.extension
    ((batchPassage P.ones.handles).sends.comp (inUnused (C := P.middle) base))
  exact reducedLow P ((h e he).extend tail (by simp))

lemma cancelFront (transfer : BirthTransfer.{u}) (hd : 1 ≤ d)
    {C : Cobordism A L} (cyl : Cylinder C) {E : Cobordism A B}
    {K : Face W B} {g : C.W.X → W.X} {ms : List (Mark L W 0 (d+1))}
    (births : Batch C.outgoing 0 (d+1) K g ms) {h : W.X → E.W.X}
    (strip : Extension K E.outgoing h) (first : h ∘ g ∘ C.incoming.map = E.incoming.map)
    {count : ℕ} (length : ms.length = count)
    {c : E.W.X → Bool} (cont : Continuous c)
    (ball : ∃ m rest, ms = m :: rest ∧ ∀ x, c (h x) = true ↔ x ∈ range m.2)
    {f : E.W.X → Z.X} (df : IsDiffeomorphism E.W.smooth Z.smooth f)
    (rg : range G.map = range (f ∘ E.outgoing.map))
    (e : Stage A H) {b : Framing M 1 d} (tube : Step G H b)
    (base : tube.glue.old ∘ f ∘ E.incoming.map = e.incoming.map)
    (feet : ∃ i : HandleData.Sphere 1, ∀ p, ∃ y, f y = G.map (b.a p) ∧ (c y = true ↔ p.1 = i)) :
    Reduced (A := A) cyl.j count U (tube.glue.old ∘ f ∘ h ∘ g ∘ cyl.j) := by
  have := E.compact
  have cp : CompactSpace Z.X := by
    obtain ⟨sf,r,_,_,rr⟩ := df
    exact rr.surjective.compactSpace (continuous_iff_continuousAt.mpr fun x => (sf x).1)
  obtain ⟨post,hpost⟩ := cutStage (asStage E) e (renamePassage df rg) (stepPassage tube) cp base
  have bt : tube.glue.old ∘ post.incoming.map = e.incoming.map := by rw [← hpost]; exact base
  have := C.compact
  have cw : CompactSpace W.X := (batchColor births (continuous_const (y := false))
    (fun _ _ => ⟨false,fun _ => rfl⟩)).1
  obtain ⟨mid,hmid⟩ := cutStage (asStage C) (asStage E) (batchPassage births)
    (extensionPassage strip) cw first
  have mm : f ∘ h ∘ mid.incoming.map = post.incoming.map := by
    rw [← hmid,← hpost]
    exact congrArg (fun k => f ∘ k) first
  clear first
  cases births with
  | start => simp at ball
  | @add X R J j ls prev Y T K z z' s _ _ _ =>
    obtain ⟨m,rest,he,col⟩ := ball
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    have cx : CompactSpace X.X := (batchColor prev (continuous_const (y := false))
      (fun _ _ => ⟨false,fun _ => rfl⟩)).1
    obtain ⟨pre,hpre⟩ := cutStage (asStage C) mid (batchPassage prev) (stepPassage s) cx hmid
    have bs : s.glue.old ∘ pre.incoming.map = mid.incoming.map := by rw [← hpre]; exact hmid
    obtain ⟨birth,O,op,sub,fix,hit⟩ := transfer (C := pre.cob) (E := mid.cob) (J := post.cob)
      s bs strip df rg mm
    have bb : birth.glue.old ∘ pre.incoming.map = post.incoming.map := by
      funext x
      exact (fix (sub (mem_range_self x))).trans
        ((congrArg (f ∘ h) (congrFun bs x)).trans (congrFun mm x))
    obtain ⟨i,hi⟩ := feet
    have split : ∃ i : HandleData.Sphere 1, ∀ p, G.map (b.a p) ∈
        (@ite (Set Z.X) (p.1 = i) (Classical.propDecidable _)
          (range birth.glue.block) (range birth.glue.old)) := by
      refine ⟨i,fun p => ?_⟩
      obtain ⟨y,hy,hc⟩ := hi p
      have heq := (hit c cont col y ⟨b.a p,hy.symm⟩).trans hc
      rw [← hy]
      split
      · exact heq.mpr (by assumption)
      · rename_i ne
        obtain ⟨w,hw⟩ := birth.glue.quotientMap.surjective (f y)
        cases w with
        | inl x => exact ⟨x,hw⟩
        | inr x => exact (ne (heq.mp ⟨x,hw⟩)).elim
    have cj := (batchPassage prev).emb.continuous.comp cyl.product.1.1.continuous
    have bj (x) : (j ∘ cyl.j) (x,0) = pre.incoming.map x :=
      (congrArg j (cyl.base x)).trans (congrFun hpre x)
    obtain ⟨pr⟩ := batchPresentation prev (inUnused (C := C) cyl.base)
    obtain ⟨l,r,_⟩ := DCollar.disjoint pre.incoming J pre.separate
    obtain ⟨v,δ,hδ,p,eq⟩ := cancelPair (C₀ := pre.cob) (C₁ := post.cob) (C₂ := e.cob)
      hd ⟨l,r⟩ birth tube bb bt split pr cj bj (Presentation.start _ _)
    obtain ⟨ε,hε,small⟩ := initialStrip (W := X) (A := A) (j := j ∘ cyl.j) cj op
      (fun x => sub ⟨x,(bj x).symm⟩)
    refine ⟨_,v,min δ ε,?_,lt_min hδ hε,p,fun x t ht =>
      (eq x t (le_min_iff.mp ht).1).trans
        (congrArg tube.glue.old (fix (small x t (le_min_iff.mp ht).2)))⟩
    rw [← length]
    simp

theorem shorteningOfComparisons (swap : Reorder.interchangeType.{u})
    (comparePair : PairComparison.{u}) (transfer : BirthTransfer.{u}) : Shortening.{u} := by
  intro d A B C D ks P hd c hc t ht cross
  obtain ⟨i,feet⟩ := crossingFeet P hc cross
  have := P.initial.compact
  apply doneBatch P
  intro e he
  have cj := (layerPassage P.births).emb.continuous.comp P.cylinder.product.1.1.continuous
  have hj (x) : (P.births.old ∘ P.cylinder.j) (x,0) = P.middle.incoming.map x :=
    (congrArg P.births.old (P.cylinder.base x)).trans (congrFun P.firstBase x)
  refine batchReduced swap comparePair hd (asStage P.middle) (j := P.births.old ∘ P.cylinder.j)
    cj hj t.1 ?_ P.ones.handles ⟨t,ht,rfl⟩ e he
  intro Y R J f df rg T N K post b s tr base
  exact cancelFront transfer hd P.cylinder P.births.handles P.births.extension P.firstBase
    P.birthCount hc.1 hc.2.2 df rg post s base
    ⟨i,fun p => ⟨_,(congrFun tr p).symm,feet p⟩⟩
end JointTopology.NoMinima

namespace JointTopology.NoMinima
open HandleData SurgeryData Set Topology Filter SmoothManifolds C3_1 Surgery.Remark
universe u
variable {n d k q : ℕ} {X Y Z : Body.{u} n}
  {W U V : Body.{u} (d+1)} {L M N A : Closed.{u} d}
  {F : Face W L} {G : Face U M} {H : Face V N}

lemma diffProduct {f : X.X → Y.X} (hf : IsDiffeomorphism X.smooth Y.smooth f) :
    ∃ e : X.X ≃ₜ Y.X, ⇑e = f ∧ openProduct (charts X.smooth) (charts Y.smooth) f := by
  obtain ⟨sf,g,sg,l,r⟩ := hf
  let e : X.X ≃ₜ Y.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (sf x).1,
    continuous_iff_continuousAt.mpr fun x => (sg x).1⟩
  refine ⟨e,rfl,e.isOpenEmbedding,fun _ _ _ b _ _ => ⟨DGlue.smoothPlots sf,fun h => ?_⟩⟩
  have eq : g ∘ f ∘ b = b := funext fun _ => l _
  rw [← eq]
  exact DGlue.smoothPlots sg h

lemma postQuotient {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace V] [TopologicalSpace W] {f : X → V} {g : Y → V}
    (h : IsQuotientMap (Sum.elim f g)) (e : V ≃ₜ W) :
    IsQuotientMap (Sum.elim (e ∘ f) (e ∘ g)) := by
  rw [show Sum.elim (e ∘ f) (e ∘ g) = e ∘ Sum.elim f g by funext x; cases x <;> rfl]
  exact e.isQuotientMap.comp h

lemma postAttachment {a : Wall k q → X.X} (s : Attachment X Y a)
    {f : Y.X → Z.X} (df : IsDiffeomorphism Y.smooth Z.smooth f) :
    ∃ t : Attachment X Z a, t.old = f ∘ s.old ∧ t.block = f ∘ s.block := by
  obtain ⟨e,rfl,prod⟩ := diffProduct df
  let p : Pushout X Z a := {
    old := e ∘ s.old
    block := e ∘ s.block
    oldEmb := e.isEmbedding.comp s.oldEmb
    blockEmb := e.isEmbedding.comp s.blockEmb
    meet := fun x w => e.injective.eq_iff.trans (s.meet x w)
    quotientMap := postQuotient s.quotientMap e }
  let R := s.rounding
  let T : Rounding p := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := e ∘ R.chart
    product := product_comp prod R.product
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun x => congrArg e (R.oldChart x)
    blockChart := fun x => congrArg e (R.blockChart x) }
  have incl {x} (h : x ∈ s.rounding.zone) : e x ∈ T.zone := by
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨y,hy,rfl⟩
  refine ⟨⟨p,s.foot,T,?_,?_,?_⟩,rfl,rfl⟩
  · intro x hx ha m b g z eq
    exact (s.original x (mt incl hx) ha m b g z eq).trans (prod.2 _ m b (s.old ∘ g) z rfl)
  · intro x hx ha m b g z eq
    exact (s.added x (mt incl hx) ha m b g z eq).trans (prod.2 _ m b (s.block ∘ g) z rfl)
  · intro x hx
    obtain ⟨U,r,op,mem,pos,sub,j,l,h,hj,hl,hh,base,eq⟩ := s.glue x (mt incl hx)
    refine ⟨U,r,op,mem,pos,sub,e ∘ j,l,h,product_comp prod hj,hl,hh,base,?_⟩
    intro w t hw
    exact ⟨congrArg e (eq w t hw).1,fun v hv => congrArg e ((eq w t hw).2 v hv)⟩

lemma postReplacement {a : Framing L k q} (s : Replacement a M)
    {f : M.X → N.X} (df : IsDiffeomorphism M.smooth N.smooth f) :
    ∃ t : Replacement a N, t.keep = f ∘ s.keep ∧ t.insert = f ∘ s.insert := by
  obtain ⟨e,rfl,prod⟩ := diffProduct (X := M.toBody) (Y := N.toBody) df
  have rg {T : Type u} (j : T → M.X) (x : M.X) : e x ∈ range (e ∘ j) ↔ x ∈ range j := by
    simp only [mem_range,Function.comp_apply,e.injective.eq_iff]
  refine ⟨⟨e ∘ s.keep,e ∘ s.insert,e.isEmbedding.comp s.kept,e.isEmbedding.comp s.inserted,
    Preserves.comp prod.2 s.keepSmooth,Preserves.comp prod.2 s.insertSmooth,
    fun x y => e.injective.eq_iff.trans (s.meet x y),postQuotient s.quotientMap e,
    s.width,s.pos,e ∘ s.seam,product_comp prod s.product,
    fun p hp => congrArg e (s.center p hp),?_⟩,rfl,rfl⟩
  intro p
  refine ⟨(rg _ _).trans (s.sides p).1,Iff.trans ?_ (s.sides p).2⟩
  simp only [mem_range,Function.comp_apply,e.injective.eq_iff]

lemma postStep {a : Framing L k q} (s : Step F G a)
    {f : U.X → V.X} (df : IsDiffeomorphism U.smooth V.smooth f)
    {g : M.X → N.X} (dg : IsDiffeomorphism M.smooth N.smooth g)
    (eq : f ∘ G.map = H.map ∘ g) :
    ∃ t : Step F H a, t.glue.old = f ∘ s.glue.old ∧ t.glue.block = f ∘ s.glue.block := by
  obtain ⟨p,hp,bp⟩ := postAttachment s.glue df
  obtain ⟨r,hr,br⟩ := postReplacement s.endMap dg
  refine ⟨⟨p,r,?_,?_⟩,hp,bp⟩
  · intro x
    rw [hr,hp]
    exact (congrFun eq _).symm.trans (congrArg f (s.oldEnd x))
  · intro x
    rw [br,bp]
    exact (congrFun eq _).symm.trans (congrArg f (s.newEnd x))

/-- Collapse a regular outgoing strip relative to the incoming end. -/
def StripCompression : Prop :=
  ∀ {d : ℕ} {A M : Closed.{u} d} (E : Cobordism A M)
    {Y : Body.{u} (d+1)} {G : Face Y M} (s : Layer E.W Y M),
    (∀ x, (s.foot x).val = E.outgoing.map x) →
    (∀ x, s.strip (x,1) = G.map x) →
    ∀ m : Stage A G, s.old ∘ E.incoming.map = m.incoming.map →
    ∃ (p : E.W.X → Y.X) (O : Set E.W.X),
      IsDiffeomorphism E.W.smooth Y.smooth p ∧ IsOpen O ∧
      range E.incoming.map ⊆ O ∧ EqOn p s.old O ∧
      ∀ c : Y.X → Bool, Continuous c → ∀ x, c (p x) = c (s.old x)

lemma extendDiff (compress : StripCompression.{u}) (E : Cobordism A M)
    {G : Face U M} {g : E.W.X → U.X} (ext : Extension E.outgoing G g)
    (m : Stage A G) (base : g ∘ E.incoming.map = m.incoming.map) :
    ∃ (p : E.W.X → U.X) (O : Set E.W.X),
      IsDiffeomorphism E.W.smooth U.smooth p ∧ IsOpen O ∧
      range E.incoming.map ⊆ O ∧ EqOn p g O ∧
      ∀ c : U.X → Bool, Continuous c → ∀ x, c (p x) = c (g x) := by
  cases ext with
  | skip => exact ⟨id,univ,Surgery.CollarLift.identity E.W,isOpen_univ,
      subset_univ _,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | strip _ s bot top => exact compress E s bot top m base

lemma diffComp {f : X.X → Y.X} {g : Y.X → Z.X} (df : IsDiffeomorphism X.smooth Y.smooth f)
    (dg : IsDiffeomorphism Y.smooth Z.smooth g) : IsDiffeomorphism X.smooth Z.smooth (g ∘ f) := by
  obtain ⟨sf,i,si,lf,rf⟩ := df
  obtain ⟨sg,j,sj,lg,rg⟩ := dg
  exact ⟨compose sf sg,i ∘ j,compose sj si,fun x => by simp [lg _,lf _],
    fun y => by simp [rf _,rg _]⟩

theorem birthTransferOfCompression (compress : StripCompression.{u}) : BirthTransfer.{u} := by
  intro d A L M N C E J z s bs Y G g ext f df rg base
  let _ := E.compact
  let _ := J.compact
  obtain ⟨e,ee,_⟩ := diffProduct (X := Y) (Y := J.W) df
  obtain ⟨m,bm⟩ := cutStage (asStage E) (asStage J) (extensionPassage ext)
    (renamePassage df rg) (e.symm.compactSpace) base
  obtain ⟨p,O,dp,ho,sub,eq,out⟩ := extendDiff compress E ext m bm
  have dpf := diffComp (X := E.W) (Y := Y) (Z := J.W) dp df
  have hi : (f ∘ p) ∘ E.incoming.map = J.incoming.map :=
    funext fun x => (congrArg f (eq (sub (mem_range_self x)))).trans (congrFun base x)
  obtain ⟨v,dv,hv⟩ := BallTube.restrictOutgoing (E := E) (C := J) dpf hi
  obtain ⟨t,ht,hb⟩ := postStep (H := J.outgoing) s dpf dv hv
  refine ⟨t,s.glue.old ⁻¹' O,ho.preimage s.glue.oldEmb.continuous,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact sub ⟨x,(congrFun bs x).symm⟩
  · intro x hx
    rw [ht]
    exact congrArg f (eq hx)
  · intro c hc col y _
    obtain ⟨x,rfl⟩ := dp.2.choose_spec.2.2.surjective y
    have inj : Function.Injective f := ee ▸ e.injective
    have ip : Function.Injective p := dp.2.choose_spec.2.1.injective
    rw [out c hc,col,hb]
    simp only [mem_range,Function.comp_apply,inj.eq_iff,ip.eq_iff]
end JointTopology.NoMinima

namespace JointTopology.NoMinima
open HandleData SurgeryData Set Topology Filter SmoothManifolds C3_1 Surgery.Remark
universe u
variable {n d k q : ℕ} {X Y Z : Body.{u} n}
  {W U V : Body.{u} (d+1)} {L M N A : Closed.{u} d}
  {F : Face W L} {G : Face U M} {H : Face V N}

lemma preAttachment {a : Wall k q → X.X} {b : Wall k q → Y.X}
    {f : X.X → Y.X} (df : IsDiffeomorphism X.smooth Y.smooth f) (eq : f ∘ a = b)
    (s : Attachment Y Z b) :
    ∃ t : Attachment X Z a, t.old = s.old ∘ f ∧ t.block = s.block := by
  subst b
  obtain ⟨e,rfl,prod⟩ := diffProduct df
  have inv : openProduct (charts Y.smooth) (charts X.smooth) e.symm :=
    ⟨e.symm.isOpenEmbedding,Preserves.inv prod.2⟩
  have bd (x) : e x ∈ boundary Y.smooth ↔ x ∈ boundary X.smooth := by
    refine ⟨fun h => ?_,boundaryForward e.isEmbedding (prod.2 x)
      (e.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x))⟩
    simpa using boundaryForward e.symm.isEmbedding (inv.2 (e x))
      (e.symm.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _)) h
  let p : Pushout X Z a := {
    old := s.old ∘ e
    block := s.block
    oldEmb := s.oldEmb.comp e.isEmbedding
    blockEmb := s.blockEmb
    meet := by
      intro x w
      simp only [Function.comp_apply,s.meet,e.injective.eq_iff]
    quotientMap := quotient e (Homeomorph.refl _) s.quotientMap }
  let R := s.rounding
  let T : Rounding p := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := R.chart
    product := R.product
    left := e.symm ∘ R.left
    right := R.right
    leftProduct := product_comp inv R.leftProduct
    rightProduct := R.rightProduct
    leftFace := fun x => by rw [← bd,Function.comp_apply,e.apply_symm_apply,R.leftFace]
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun x => by
      change s.old (e (e.symm (R.left x))) = _
      rw [e.apply_symm_apply]; exact R.oldChart x
    blockChart := R.blockChart }
  have foot : framed X a := by
    refine ⟨s.foot.1,?_,e.isEmbedding.of_comp_iff.mp s.foot.2.2.1,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (bd _).mp (s.foot.2.1 ⟨z,rfl⟩)
    · rintro x m u g t rfl
      exact (s.foot.2.2.2 _ m u g t rfl).trans (prod.2 _ m u (a ∘ g) t rfl).symm
  refine ⟨⟨p,foot,T,?_,s.added,?_⟩,rfl,rfl⟩
  · intro x hx ha m u g t hg
    have hn : e x ∉ range (e ∘ a) := fun ⟨z,hz⟩ => ha ⟨z,e.injective hz⟩
    exact (prod.2 x m u g t hg).trans (s.original _ hx hn m u (e ∘ g) t (congrArg e hg))
  · intro x hx
    obtain ⟨U,r,op,mem,pos,sub,j,l,h,hj,hl,hh,base,agree⟩ := s.glue x hx
    refine ⟨U,r,op,mem,pos,sub,j,e.symm ∘ l,h,hj,product_comp inv hl,hh,?_,?_⟩
    · intro w hw
      exact ⟨e.symm_apply_eq.mpr (base w hw).1,(base w hw).2⟩
    · intro w t hw
      refine ⟨?_,(agree w t hw).2⟩
      change _ = s.old (e (e.symm (l w)))
      rw [e.apply_symm_apply]
      exact (agree w t hw).1

lemma preReplacement {a : Framing L k q} {b : Framing M k q}
    {f : L.X → M.X} (df : IsDiffeomorphism L.smooth M.smooth f) (eq : f ∘ a.a = b.a)
    (s : Replacement b N) :
    ∃ t : Replacement a N, (∀ x, ∃ y : complement b, y.val = f x.val ∧ t.keep x = s.keep y) ∧
      t.insert = s.insert := by
  obtain ⟨e,rfl,prod⟩ := diffProduct (X := L.toBody) (Y := M.toBody) df
  have comp (x) : x ∈ complement a ↔ e x ∈ complement b := by
    unfold complement
    rw [← eq,image_comp,mem_compl_iff,mem_compl_iff,e.injective.mem_set_image]
  let j := e.subtype comp
  refine ⟨⟨s.keep ∘ j,s.insert,s.kept.comp j.isEmbedding,s.inserted,?_,s.insertSmooth,?_,
    quotient j (Homeomorph.refl _) s.quotientMap,s.width,s.pos,s.seam,s.product,s.center,?_⟩,
    fun x => ⟨j x,rfl,rfl⟩,rfl⟩
  · intro x m u g t _
    exact (prod.2 _ m u (Subtype.val ∘ g) t rfl).trans (s.keepSmooth _ m u (j ∘ g) t rfl)
  · intro x y
    rw [Function.comp_apply,s.meet,← eq]
    exact exists_congr fun z => and_congr_left fun _ => e.injective.eq_iff
  · intro x
    rw [j.surjective.range_comp]
    exact s.sides x

lemma preStep {a : Framing L k q} {b : Framing M k q}
    {f : W.X → U.X} (df : IsDiffeomorphism W.smooth U.smooth f)
    {g : L.X → M.X} (dg : IsDiffeomorphism L.smooth M.smooth g)
    (eq : f ∘ F.map = G.map ∘ g) (foot : g ∘ a.a = b.a) (s : Step G H b) :
    ∃ t : Step F H a, t.glue.old = s.glue.old ∘ f ∧ t.glue.block = s.glue.block := by
  have e : f ∘ (F.map ∘ a.a) = G.map ∘ b.a := by
    rw [← Function.comp_assoc,eq,Function.comp_assoc,foot]
  obtain ⟨p,hp,bp⟩ := preAttachment df e s.glue
  obtain ⟨r,hr,br⟩ := preReplacement dg foot s.endMap
  refine ⟨⟨p,r,?_,?_⟩,hp,bp⟩
  · intro x
    obtain ⟨y,hy,h⟩ := hr x
    rw [h,s.oldEnd,hp,hy]
    exact congrArg s.glue.old (congrFun eq x.val).symm
  · intro x
    rw [br,bp,s.newEnd]

/-- Single-tube uniqueness with one additional, disjoint framed foot
kept pointwise. The first equality on a neighborhood is the same one
as in BallTube.uniqueStep. -/
def RelativeTube : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a b : Framing M 1 d}, Disjoint (range a.a) (range b.a) →
    ∀ (S : Step D.outgoing E.outgoing a) (T : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    T.glue.old ∘ D.incoming.map = C.incoming.map →
    ∃ (f : E.W.X → C.W.X) (O : Set D.W.X),
      IsDiffeomorphism E.W.smooth C.W.smooth f ∧
      IsOpen O ∧ range D.incoming.map ⊆ O ∧ EqOn (f ∘ S.glue.old) T.glue.old O ∧
      ∀ p, f (S.glue.old (D.outgoing.map (b.a p))) = T.glue.old (D.outgoing.map (b.a p))

theorem pairComparisonOfRelativeTube (localTube : RelativeTube.{u}) : PairComparison.{u} := by
  intro d hd A L B N C E J a b apart f g h f' g' h' p q
  obtain ⟨M,D,s,w,t,hs,ht,hw,rfl,rfl,rfl⟩ := p
  obtain ⟨R,K,v,w',u,hv,hu,hw',rfl,rfl,rfl⟩ := q
  obtain ⟨k,O,dk,ho,sub,agr,fix⟩ := localTube hd apart s v hs hv
  have ki : k ∘ D.incoming.map = K.incoming.map := by
    rw [← hs,← hv]
    exact funext fun x => agr (sub (mem_range_self x))
  obtain ⟨l,dl,kl⟩ := BallTube.restrictOutgoing (E := D) (C := K) dk ki
  have foot : l ∘ w.a = w'.a := by
    funext x
    apply (faceParam K.outgoing).inj
    exact (congrFun kl (w.a x)).symm.trans ((congrArg k (congrFun hw x)).trans
      ((fix x).trans (congrFun hw' x).symm))
  obtain ⟨z,hz,_⟩ := preStep dk dl kl foot u
  have hi : z.glue.old ∘ D.incoming.map = J.incoming.map := by
    rw [hz,Function.comp_assoc,ki,hu]
  obtain ⟨j,_,dj,_,_,U,op,inc,he⟩ := BallTube.uniqueStep hd t z ht hi
  refine ⟨j,O ∩ s.glue.old ⁻¹' U,dj,ho.inter (op.preimage s.glue.oldEmb.continuous),
    subset_inter sub ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact inc ⟨x,(congrFun hs x).symm⟩
  · intro x hx
    have eq := he hx.2
    rw [hz] at eq
    exact eq.trans (congrArg u.glue.old (agr hx.1))

/-- Reduction to two local geometric statements. Both statements
are proved separately or retained explicitly as open arguments. -/
theorem localReduction (swap : Reorder.interchangeType.{u})
    (order : Reorder.reorderType.{u}) (height : TraceMorse.heightType.{u})
    (localTube : RelativeTube.{u}) (compress : StripCompression.{u}) :
    Contracts.relativeMorseWithoutMinimaType.{u} :=
  reduction order height (shorteningOfComparisons swap
    (pairComparisonOfRelativeTube localTube) (birthTransferOfCompression compress))

end JointTopology.NoMinima
namespace JointTopology.NoMinima
open HandleData SurgeryData Set Topology Filter SmoothManifolds C3_1 MorseData ModelData
universe u
variable {d : ℕ} {W Y : Body.{u} (d+1)} {M : Closed.{u} d}

lemma stripTime (s : Layer W Y M) :
    ∃ f : Y.X → ℝ, IsSmoothReal Y.smooth f ∧ ∀ z, f (s.strip z) = z.2.val := by
  obtain ⟨P⟩ := Surgery.TraceCharts.productCylinder M
  have emb := Decomposition.plotEmbedding (X := Time.bulkBody P.S) (Y := Y)
    s.stripEmb (fun z _ D g x e => (P.product D g x).symm.trans (s.product z _ D g x e))
  let t : M.X × unitInterval → ℝ := fun z => z.2.val
  have ht : IsSmoothReal P.S t := by
    intro x
    obtain ⟨c,hc,hx⟩ := P.S.smoothStructure.property.1.1 x
    apply scalarContDiffAt_of_chart P.S.smoothStructure.property.1 hc hx
    obtain ⟨U,o,m,G,h,e⟩ := ((P.product _ c.symm (c x)).mpr
      (chartPlot (X := Time.bulkBody P.S) hc hx)).2
    refine ⟨U,o,m,G,h,?_⟩
    filter_upwards [(c.continuousAt hx).eventually e,c.open_source.mem_nhds hx] with y hy hys
    exact hy.trans (congrArg t (c.left_inv hys))
  let _ := M.closed.1
  let _ := Y.smooth.topologicalManifold.hausdorff
  exact SubmanifoldExtension.scalar_embedding_extension_closed P.S Y.smooth s.strip emb
    (isCompact_range s.stripEmb.continuous).isClosed t ht

lemma stripRegular (s : Layer W Y M) {f : Y.X → ℝ}
    (eq : ∀ z, f (s.strip z) = z.2.val) (x : M.X) (t : unitInterval) :
    ¬ IsCritical Y.smooth f (s.strip (x,t)) := by
  rintro ⟨c,g,⟨hc,hx,U,ho,hm,hg,h⟩,hz⟩
  let D := {z : ModelData.Euclidean 1 | z 0 ∈ unitInterval}
  let L : ℝ → ModelData.Euclidean 1 := fun r _ => r
  let p : D := ⟨L t,t.property⟩
  let v : D → M.X × unitInterval := fun y => (x,⟨y.val 0,y.property⟩)
  have hv : pair (charts M.smooth) (ambient Subtype.val) D v p :=
    ⟨⟨continuousAt_const,fun d _ _ =>
      ⟨univ,isOpen_univ,trivial,fun _ => (d x).val,contDiffOn_const,EventuallyEq.rfl⟩⟩,
      univ,isOpen_univ,trivial,fun y => y 0,(contDiff_apply ℝ _ (0 : Fin 1)).contDiffOn,
      EventuallyEq.rfl⟩
  have H := (s.product (x,t) _ _ v p rfl).mp hv
  obtain ⟨V,hV,mp,G,dG,eG⟩ := H.2 c hc hx
  have dl : DifferentiableAt ℝ L t.val := by unfold L; fun_prop
  have dg := (hg.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have e : (G ∘ L) t.val = (c (s.strip (x,t))).val := eG.eq_of_nhds
  rw [← e] at dg hz
  have d := dg.hasFDerivAt.comp_hasDerivAt t.val
    (((dG.contDiffAt (hV.mem_nhds mp)).differentiableAt (by simp)).comp t.val dl).hasDerivAt
  rw [hz,zero_apply] at d
  have ev : ∀ᶠ y in 𝓝 p, g (G y.val) = y.val 0 := by
    filter_upwards [eG,H.1.eventually h] with y hy hf
    rw [hy]
    exact hf.trans (eq (v y))
  obtain ⟨B,hB,op,mem⟩ := mem_nhds_iff.mp ev
  obtain ⟨A,o,rfl⟩ := isOpen_induced_iff.mp op
  have ee : id =ᶠ[𝓝[unitInterval] t.val] g ∘ G ∘ L := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (dl.continuousAt (o.mem_nhds mem))] with r hr ha
    exact (hB (show (⟨L r,hr⟩ : D) ∈ Subtype.val ⁻¹' A from ha)).symm
  exact one_ne_zero ((uniqueDiffOn_Icc zero_lt_one _ t.property).eq_deriv _
    (hasDerivAt_id t.val).hasDerivWithinAt
    (d.hasDerivWithinAt.congr_of_eventuallyEq ee ev.self_of_nhds.symm))

open InteriorInverse
lemma stripSide [CompactSpace W.X] (s : Layer W Y M) {f : Y.X → ℝ}
    (hf : IsSmoothReal Y.smooth f) (eq : ∀ z, f (s.strip z) = z.2.val) :
    range s.strip ⊆ interior {y | 0 ≤ f y → y ∈ range s.strip} := by
  let _ := Y.smooth.topologicalManifold.hausdorff
  let _ := M.closed.1
  have ca := (isCompact_range s.stripEmb.continuous).isClosed
  have cb := (isCompact_range (show Continuous s.old from
    continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1)).isClosed
  have cover (y) : y ∈ range s.strip ∨ y ∈ range s.old := by
    change y ∈ range s.strip ∪ range s.old
    rw [s.cover]; trivial
  rintro _ ⟨⟨x,t⟩,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  by_cases ht : t = 0
  · subst t
    let p := s.strip (x,0)
    have h0 : f p = 0 := eq (x,0)
    obtain ⟨e,G,h⟩ := RegularSlab.scalarExtension hf p
    have hn : fderiv ℝ G (e p).val ≠ 0 := fun hz => stripRegular s eq x 0 ⟨e,G,h,hz⟩
    obtain ⟨he,hp,V,hV,hv,hG,eg⟩ := h
    have src : p ∈ (ambientChart e).source := by
      refine ⟨hp,?_⟩
      by_contra hb
      exact zero_ne_one ((s.top (x,0)).mp ((intrinsicBoundary_iff_chart Y.smooth e he _ hp).mpr
        ((mem_modelFace_iff_not_mem_interior (e p)).mpr hb)))
    have near : ∀ᶠ z in 𝓝 (e p).val, ContDiffAt ℝ (⊤ : ℕ∞) G z :=
      (hV.eventually_mem hv).mono fun z hz => hG.contDiffAt (hV.mem_nhds hz)
    have seam : ∀ᶠ q in 𝓝 p, q ∈ range s.strip → q ∈ range s.old → f q = f p := by
      refine Eventually.of_forall ?_
      rintro _ ⟨z,rfl⟩ hz
      rw [eq,(s.meet z).mp hz,h0]
      rfl
    have freq : ∃ᶠ q in 𝓝 p, q ∈ range s.strip ∧ f p < f q := by
      intro bad
      have ct : Continuous (fun t : unitInterval => s.strip (x,t)) :=
        s.stripEmb.continuous.comp (continuous_const.prodMk continuous_id)
      have ev := (ct.tendsto 0).eventually bad
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at ev
      obtain ⟨U,hU,hu⟩ := Filter.mem_comap.mp ev
      obtain ⟨t,ht,ht',htU⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
        (eventually_nhdsWithin_of_eventually_nhds (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U from hU)))).exists
      let r : unitInterval := ⟨t,ht.le,ht'.le⟩
      exact hu (show r ∈ Subtype.val ⁻¹' U from htU) ⟨mem_range_self (x,r),by
        rw [h0,eq]; exact ht⟩
    have res := RegularSlab.positiveSide ca cb cover _ src G near hn eg seam freq
    rw [h0] at res
    exact res
  · exact Filter.mem_of_superset (cb.isOpen_compl.mem_nhds
      (show s.strip (x,t) ∉ range s.old from fun h => ht ((s.meet _).mp h)))
      (fun y hy _ => (cover y).resolve_right hy)

/-- A smooth defining function for the old body with the given strip
as its entire nonnegative part. -/
theorem stripHeight [CompactSpace W.X] (s : Layer W Y M) :
    ∃ h : Y.X → ℝ, IsSmoothReal Y.smooth h ∧ (∀ z, h (s.strip z) = z.2.val) ∧
      range s.old = sublevel h 0 ∧ range s.strip = slab h 0 1 ∧
      (∀ y, h y ≤ 1) ∧ ∀ y ∈ slab h 0 1, ¬ IsCritical Y.smooth h y := by
  let _ := M.closed.1
  obtain ⟨f,hf,eq⟩ := stripTime s
  obtain ⟨χ,hχ,hr,⟨V,_,hv,he⟩,hs,_⟩ :=
    Partition.compactSmoothCutoff Y.smooth _ _ (isCompact_range s.stripEmb.continuous)
      isOpen_interior (stripSide s hf eq)
  let h := fun y => χ y * (f y + 1) + (-1)
  have eh (z) : h (s.strip z) = z.2.val := by
    simp [h,he (hv (mem_range_self z)),eq]
  have neg (y) (hy : y ∉ range s.strip) : h y < 0 := by
    by_cases h' : y ∈ tsupport χ
    · have lt : f y < 0 := lt_of_not_ge fun hg => hy (interior_subset (hs h') hg)
      obtain ⟨lo,hi⟩ := hr y
      unfold h
      by_cases hz : χ y = 0
      · simp [hz]
      nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne lo (Ne.symm hz)) lt]
    · simp [h,(notMem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds]
  have slabEq : range s.strip = slab h 0 1 := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      change h (s.strip z) ∈ Icc (0:ℝ) 1
      rw [eh]; exact z.2.property
    · exact fun hy => by_contra fun hn => (neg y hn).not_ge hy.1
  refine ⟨h,fun y => ScalarContDiffAt.add (ScalarContDiffAt.mul (hχ y)
    (ScalarContDiffAt.add (hf y) (ScalarContDiffAt.const _ _ _ _)))
      (ScalarContDiffAt.const _ _ _ _),eh,?_,slabEq,?_,?_⟩
  · ext y
    change y ∈ range s.old ↔ h y ≤ 0
    by_cases hy : y ∈ range s.strip
    · obtain ⟨z,rfl⟩ := hy
      rw [s.meet,eh]
      exact ⟨fun e => by rw [e]; exact le_rfl,
        fun e => Subtype.ext (le_antisymm e z.2.property.1)⟩
    · have cov : y ∈ range s.strip ∪ range s.old := by rw [s.cover]; trivial
      exact iff_of_true (cov.resolve_left hy) (neg y hy).le
  · intro y
    by_cases hy : y ∈ range s.strip
    · exact (slabEq ▸ hy : y ∈ slab h 0 1).2
    · exact (neg y hy).le.trans zero_le_one
  · rw [← slabEq]
    rintro _ ⟨⟨x,t⟩,rfl⟩
    exact stripRegular s eh x t

end JointTopology.NoMinima
namespace JointTopology.NoMinima
open HandleData SurgeryData Set Topology Filter SmoothManifolds C3_1 MorseData ModelData
universe u
variable {d : ℕ} {W Y : Body.{u} (d+1)} {M : Closed.{u} d}

lemma stripCollar [CompactSpace W.X] {G : Face Y M} (s : Layer W Y M)
    (top : ∀ x, s.strip (x,1) = G.map x)
    {h : Y.X → ℝ} (eh : ∀ z, h (s.strip z) = z.2.val) :
    ∃ R : HandleData.Collar M.smooth Y G.map, ∀ z, h (R.j z) = 1 - z.2.val := by
  let r : Ico (0:ℝ) 1 → unitInterval := fun t =>
    ⟨1-t.val,sub_nonneg.mpr t.property.2.le,sub_le_self _ t.property.1⟩
  have er : IsEmbedding r := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    have e : IsEmbedding (fun x : ℝ => 1-x) :=
      IsEmbedding.of_leftInverse (f := fun x : ℝ => 1-x) (fun x => sub_sub_cancel _ _)
        (by fun_prop) (by fun_prop)
    exact e.comp IsEmbedding.subtypeVal
  let j := s.strip ∘ Prod.map (id : M.X → M.X) r
  have ej : IsEmbedding j := s.stripEmb.comp (IsEmbedding.id.prodMap er)
  have rg : range j = (range s.old)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨x,t⟩,rfl⟩ hy
      have e : r t = 0 := (s.meet _).mp hy
      exact (sub_pos.mpr t.property.2).ne' (congrArg Subtype.val e)
    · intro hy
      have cov : y ∈ range s.strip ∪ range s.old := by rw [s.cover]; trivial
      obtain ⟨⟨x,t⟩,rfl⟩ := cov.resolve_right hy
      have pos : 0 < t.val := lt_of_le_of_ne t.property.1
        (fun eq => hy ((s.meet _).mpr (Subtype.ext eq.symm)))
      let u : Ico (0:ℝ) 1 := ⟨1-t.val,sub_nonneg.mpr t.property.2,sub_lt_self _ pos⟩
      have ru : r u = t := Subtype.ext (sub_sub_cancel _ _)
      exact ⟨(x,u),congrArg s.strip (Prod.ext rfl ru)⟩
  let _ := Y.smooth.topologicalManifold.hausdorff
  have op : IsOpen (range j) := rg.symm ▸ (isCompact_range (show Continuous s.old from
    continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1)).isClosed.isOpen_compl
  refine ⟨⟨1,zero_lt_one,j,?_,?_,⟨⟨ej,op⟩,?_⟩⟩,fun z => eh _⟩
  · intro x
    rw [← top]; apply congrArg s.strip; exact Prod.ext rfl (Subtype.ext (sub_zero (1:ℝ)))
  · intro p
    exact (s.top (p.1,r p.2)).trans (by
      change r p.2 = 1 ↔ _
      rw [Subtype.ext_iff]
      change 1 - p.2.val = (1:ℝ) ↔ _
      exact sub_eq_self)
  · intro z m D g x _
    refine Iff.trans ?_ (s.product _ m D (Prod.map id r ∘ g) x rfl)
    exact and_congr Iff.rfl (Surgery.TraceCharts.goodOneSub (x := x)
      (f := fun y => (g y).2.val)).symm

open RegularSlab Surgery.TraceCharts.Prepared
variable {A : Closed.{u} d} {G : Face Y M}
lemma stripBand [CompactSpace W.X] (s : Layer W Y M)
    (top : ∀ x, s.strip (x,1) = G.map x) (m : Stage A G)
    {h : Y.X → ℝ} (sh : IsSmoothReal Y.smooth h)
    (eh : ∀ z, h (s.strip z) = z.2.val)
    (upper : ∀ y, h y ≤ 1)
    (sl : range s.strip = slab h 0 1)
    (reg : ∀ y ∈ slab h 0 1, ¬ IsCritical Y.smooth h y) :
    ∃ c : ℝ, c < 0 ∧ (∀ y ∈ range m.incoming.map, h y < c) ∧
      ProductConclusion Y.smooth h c 1 ∧ AbsorbConclusion Y.smooth h 0 1 ∧
      Disjoint (level h 0) (boundary Y.smooth) := by
  let _ := m.compact
  let _ := Y.smooth.topologicalManifold.hausdorff
  let _ := A.closed.1
  have ch := scalarContinuous sh
  have inn : unusedEnd G = range m.incoming.map := unused m.cob
  let K := {y | ¬ IsCritical Y.smooth h y}ᶜ ∪ range m.incoming.map
  have ck : IsClosed K := (regularOpen sh).isClosed_compl.union
    (isCompact_range (embeddingParam (faceParam m.incoming)).continuous).isClosed
  have out (y) (hy : y ∈ slab h 0 1) (hb : y ∈ boundary Y.smooth) :
      ∃ x, G.map x = y ∧ h y = 1 := by
    obtain ⟨⟨x,t⟩,rfl⟩ := (show y ∈ range s.strip by rwa [sl])
    have ht : t = 1 := (s.top _).mp hb
    subst t
    exact ⟨x,(top x).symm,eh _⟩
  have low (y) (hy : y ∈ K) (up : h y ≤ 1) : h y < 0 := by
    by_contra! hn
    rcases hy with bad|inc
    · exact bad (reg y ⟨hn,up⟩)
    rw [← inn] at inc
    obtain ⟨x,hx,_⟩ := out y ⟨hn,up⟩ inc.1
    exact inc.2 ⟨x,hx⟩
  obtain ⟨c,hc,hk⟩ : ∃ c : ℝ, c < 0 ∧ ∀ y ∈ K, h y < c := by
    rcases K.eq_empty_or_nonempty with e|ne
    · exact ⟨-1,by norm_num,by simp [e]⟩
    obtain ⟨y,hy,mx⟩ := ck.isCompact.exists_isMaxOn ne ch.continuousOn
    obtain ⟨c,hc,hc'⟩ := exists_between (low y hy (upper y))
    exact ⟨c,hc',fun z hz => lt_of_le_of_lt (mx hz) hc⟩
  obtain ⟨R,er⟩ := stripCollar s top eh
  have claim (a : ℝ) (ha : c ≤ a) (le : a ≤ 0) : Claim Y.smooth h a 1 := by
    apply RegularSlab.cobordism m.cob h a 1
    intro p hp hb
    have hn : p ∉ range m.incoming.map :=
      fun hi => (hk p (.inr hi)).not_ge (ha.trans hp.1)
    rw [← inn] at hn
    obtain ⟨x,rfl⟩ := (show p ∈ range G.map from by_contra fun h => hn ⟨hb,h⟩)
    exact Or.inr ⟨by rw [← top]; exact eh _,x,R,rfl,Eventually.of_forall er⟩
  have compact (a : ℝ) : IsCompact (slab h a 1) := (isClosed_Icc.preimage ch).isCompact
  refine ⟨c,hc,fun y hy => hk y (.inr hy),
    (claim c le_rfl hc.le (hc.trans zero_lt_one) sh (compact c) ?_).1,
    (claim 0 hc.le le_rfl zero_lt_one sh (compact 0) reg).2,?_⟩
  · intro y hy bad
    exact (hk y (.inl (fun n => n bad))).not_ge hy.1
  · apply disjoint_left.mpr
    intro y hy hb
    change h y = 0 at hy
    obtain ⟨_,_,e⟩ := out y ⟨hy.ge,hy.le.trans zero_le_one⟩ hb
    exact zero_ne_one (hy.symm.trans e)

lemma bandColor {h : Y.X → ℝ} {c : ℝ} (hc : c < 0)
    (prod : ProductConclusion Y.smooth h c 1)
    (e : sublevel h 0 ≃ₜ sublevel h 1)
    (fix : ∀ p : sublevel h 0, h p.val ≤ c → (e p).val = p.val)
    (b : Y.X → Bool) (hb : Continuous b) (p : sublevel h 0) :
    b (e p).val = b p.val := by
  by_cases hp : h p.val ≤ c
  · rw [fix p hp]
  obtain ⟨P,height,_,_⟩ := prod.2
  let y : slab h c 1 := ⟨p.val,le_of_not_ge hp,le_trans p.property zero_le_one⟩
  let l := (P.symm y).1
  let t : Icc c 0 := ⟨h p.val,le_of_not_ge hp,p.property⟩
  let r : Icc c 0 → Icc c 1 := Set.inclusion (Icc_subset_Icc_right zero_le_one)
  let v : Icc c 0 → sublevel h 0 := fun z =>
    ⟨(P (l,r z)).val,by change h (P (l,r z)).val ≤ 0; rw [height]; exact z.property.2⟩
  have cr : Continuous r := continuous_subtype_val.subtype_mk _
  have cv : Continuous v :=
    (continuous_subtype_val.comp (P.continuous.comp (continuous_const.prodMk cr))).subtype_mk _
  have vt : v t = p := by
    have u : (l,r t) = P.symm y := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      exact ((height (P.symm y)).symm.trans (congrArg (fun z => h z.val)
        (P.apply_symm_apply y))).symm
    apply Subtype.ext
    exact congrArg (fun a : slab h c 1 => a.val) ((congrArg P u).trans (P.apply_symm_apply y))
  let z : Icc c 0 := ⟨c,le_rfl,hc.le⟩
  have fz : (e (v z)).val = (v z).val :=
    fix _ (le_of_eq (height (l,r z)))
  have same (g : sublevel h 0 → Bool) (hg : Continuous g) : g p = g (v z) := by
    have : PreconnectedSpace (Icc c 0) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    rw [← vt]
    exact (hg.comp cv).image_eq_of_connectedComponent_eq t z (by
      rw [PreconnectedSpace.connectedComponent_eq_univ,PreconnectedSpace.connectedComponent_eq_univ])
  exact (same (fun q => b (e q).val) (hb.comp (continuous_subtype_val.comp e.continuous))).trans
    ((congrArg b fz).trans (same (fun q => b q.val) (hb.comp continuous_subtype_val)).symm)

theorem compressStrip : StripCompression.{u} := by
  intro d A M E Y G s _ top m base
  let _ := E.compact
  let _ := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨h,sh,eh,old,sl,upper,reg⟩ := stripHeight s
  obtain ⟨c,hc,inc,prod,absorb,dis⟩ := stripBand s top m sh eh upper sl reg
  have ch := scalarContinuous sh
  obtain ⟨e,fix,plots⟩ := absorb dis {y | c < h y} (isOpen_lt continuous_const ch)
    (fun y hy => hc.trans_le hy.1)
  have em := ((continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).isClosedEmbedding
      s.oldEmb.2.1).isEmbedding
  let a := em.toHomeomorph.trans (Homeomorph.setCongr old)
  have whole : sublevel h 1 = univ := eq_univ_of_forall upper
  let b := (Homeomorph.setCongr whole).trans (Homeomorph.Set.univ Y.X)
  let p := a.trans (e.trans b)
  have hp (x) : matchesAt (charts E.W.smooth) (charts Y.smooth) p x := by
    intro n S g t _
    exact (paramPlots (paramEmb s.oldEmb) em g t).trans (plots _ n S (a ∘ g) t rfl)
  have dp : IsDiffeomorphism E.W.smooth Y.smooth p := by
    refine ⟨DGlue.smoothOfMatches p.continuous hp,p.symm,
      DGlue.smoothOfMatches p.symm.continuous ?_,p.symm_apply_apply,p.apply_symm_apply⟩
    intro y n S g t _
    have e' := hp _ n S (p.symm ∘ g) t rfl
    rw [show p ∘ p.symm ∘ g = g from funext fun _ => p.apply_symm_apply _] at e'
    exact e'.symm
  refine ⟨p,{x | h (s.old x) < c},dp,isOpen_lt (ch.comp em.continuous) continuous_const,
    ?_,fun x hx => fix (a x) (not_lt.mpr (show h (a x).val ≤ c from (show h (s.old x) < c from hx).le)),?_⟩
  · rintro _ ⟨x,rfl⟩
    exact inc _ ⟨x,(congrFun base x).symm⟩
  · intro k ck x
    exact bandColor (Y := Y) hc prod e (fun q hq => fix q (not_lt.mpr hq)) k ck (a x)

theorem reductionToRelativeTube (swap : Reorder.interchangeType.{u})
    (order : Reorder.reorderType.{u}) (height : TraceMorse.heightType.{u})
    (localTube : RelativeTube.{u}) : Contracts.relativeMorseWithoutMinimaType.{u} :=
  localReduction swap order height localTube compressStrip

end JointTopology.NoMinima

namespace JointTopology
universe u

/-- Match both the incoming germ and the parametrized foot of the next tube. -/
theorem NoMinima.relativeTube : NoMinima.RelativeTube.{u} := by
  intro d hd A M N L D E C a b apart S T hs ht
  obtain ⟨F,t,U,h⟩ := BallTube.protectedSharp hd apart S T hs ht
  exact BallTube.roundProtected hd apart S T hs ht F t U h

theorem Contracts.relativeMorseWithoutMinima_conditional
    (swap : Reorder.interchangeType.{u})
    (order : Reorder.reorderType.{u})
    (height : TraceMorse.heightType.{u}) :
    Contracts.relativeMorseWithoutMinimaType.{u} :=
  NoMinima.reductionToRelativeTube swap order height NoMinima.relativeTube

end JointTopology

section
universe manual_level0
theorem _root_.«JointTopology».«Contracts».«relativeMorseWithoutMinima» : _root_.«JointTopology».«Contracts».«relativeMorseWithoutMinimaType».{manual_level0} :=
  @_root_.«JointTopology».«Contracts».«relativeMorseWithoutMinima_conditional».{manual_level0} (@_root_.«JointTopology».«Reorder».«interchange».{manual_level0}) (@_root_.«JointTopology».«Reorder».«reorder».{manual_level0}) (@_root_.«JointTopology».«TraceMorse».«height».{manual_level0})
end
