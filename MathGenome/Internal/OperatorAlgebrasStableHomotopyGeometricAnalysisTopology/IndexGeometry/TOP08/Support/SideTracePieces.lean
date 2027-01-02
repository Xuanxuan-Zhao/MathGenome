import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideTracePieces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideRegularFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Trace
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds
universe u
variable {d : ℕ} {C : Region.{u} d} {H K : Height C} {a b c : ℝ}

def above (H : Height C) (a : ℝ) : Set C.W.X :=
  {x | IsCritical C.W.smooth H.h x ∧ a < H.h x}

theorem finiteAbove (H : Height C) (a : ℝ) : (above H a).Finite :=
  H.finite.subset fun _ h => h.1

theorem belowTop (H : Height C) (x) (hx : IsCritical C.W.smooth H.h x) : H.h x < 1 := by
  refine lt_of_le_of_ne (H.bounds x).2 fun e => H.interior x hx ?_
  rw [← C.ends, ← H.top]
  exact Or.inr e

theorem leastPoint (hs : (above H a).Nonempty) :
    ∃ p ∈ above H a, ∀ x ∈ above H a, x ≠ p → H.h p < H.h x := by
  have hc : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  obtain ⟨p,hp,hm⟩ := (finiteAbove H a).isCompact.exists_isMinOn hs hc.continuousOn
  exact ⟨p,hp,fun x hx hn => lt_of_le_of_ne (hm hx)
    (fun e => hn (H.distinct hx.1 hp.1 e.symm))⟩

/-- The scalar changes leave every earlier level fixed and preserve the
indices there. This permits pasting without identifying different flows. -/
structure Earlier (H K : Height C) (t : ℝ) : Prop where
  levels : ∀ s ≤ t, level K.h s = level H.h s
  crit : ∀ x, IsCritical C.W.smooth K.h x ↔ IsCritical C.W.smooth H.h x
  index : ∀ x, H.h x ≤ t → ∀ k, HasIndex C.W.smooth H.h x k → HasIndex C.W.smooth K.h x k

theorem Earlier.slabEq (e : Earlier H K c) (h : b ≤ c) :
    slab K.h a b = slab H.h a b := by
  ext x
  constructor
  · intro hx
    have eq : H.h x = K.h x := show x ∈ level H.h (K.h x) by
      rw [← e.levels _ (hx.2.trans h)]
      exact rfl
    exact (show H.h x ∈ Icc a b by rw [eq]; exact hx)
  · intro hx
    have eq : K.h x = H.h x := show x ∈ level K.h (H.h x) by
      rw [e.levels _ (hx.2.trans h)]
      exact rfl
    exact (show K.h x ∈ Icc a b by rw [eq]; exact hx)

theorem Earlier.piece (e : Earlier H K c) (h : b ≤ c) {k q} (P : Piece H a b k q) :
    Nonempty (Piece K a b k q) := by
  have l := e.levels a (P.interval.2.1.le.trans h)
  have eq (x) (hx : x ∈ range P.inner ∪ range P.outer) : K.h x = H.h x := by
    rw [P.cover] at hx
    change x ∈ level K.h (H.h x)
    rw [e.levels _ (hx.2.trans h)]
    exact rfl
  let E := (Homeomorph.setCongr (congrArg (fun S => S \ P.foot '' {p | ‖p.2.val‖ < 1}) l)).prodCongr
    (Homeomorph.refl (Icc a b))
  refine ⟨{ dim := P.dim, interval := P.interval, size := P.size, pos := P.pos
            inner := P.inner, emb := P.emb, smooth := P.smooth
            time := fun z => (eq _ (.inl (mem_range_self z))).trans (P.time z)
            foot := P.foot, free := P.free, low := P.low, high := P.high
            left := ⟨P.left.1, l.symm ▸ P.left.2.1, P.left.2.2⟩
            right := ⟨P.right.1, (e.levels b h).symm ▸ P.right.2.1, P.right.2.2⟩
            critical := ?_
            outer := P.outer ∘ E
            exterior := ⟨P.exterior.1.comp E.isEmbedding,fun z n s g x hx =>
              P.exterior.2 (E z) n s (E ∘ g) x (congrArg E hx)⟩
            start := fun p => P.start (E p)
            height := fun p => (eq _ (.inr (mem_range_self (E p)))).trans (P.height _)
            cover := by rw [E.surjective.range_comp,e.slabEq h,P.cover]
            meet := fun z p => P.meet z (E p)
            fixed := ?_ }⟩
  · obtain ⟨z,hz,hi,hc⟩ := P.critical
    have hz' : P.inner z ∈ slab H.h a b := by rw [← P.cover]; exact .inl (mem_range_self z)
    rw [e.slabEq h]
    exact ⟨z,hz,e.index _ (hz'.2.trans h) k hi,fun x hx => (e.crit x).trans (hc x hx)⟩
  · obtain ⟨r,hr⟩ := P.fixed
    refine ⟨r,fun p hp t ht => ?_⟩
    obtain ⟨hn,z,hz,hs⟩ := hr p hp t ht
    obtain ⟨w,rfl⟩ := E.surjective z
    exact ⟨hn,w,hz,hs⟩

theorem Earlier.trans {L : Height C} (e : Earlier H K a) (g : Earlier K L b)
    (hab : a ≤ b) : Earlier H L a where
  levels s hs := (g.levels _ (hs.trans hab)).trans (e.levels _ hs)
  crit x := (g.crit x).trans (e.crit x)
  index x hx k i := by
    have eq : K.h x = H.h x := show x ∈ level K.h (H.h x) by
      rw [e.levels _ hx]
      exact rfl
    exact g.index _ (eq.symm ▸ hx.trans hab) _ (e.index x hx k i)

def Prefix (H : Height C) (a : ℝ) :=
  ∀ K : Height C, Earlier H K a → ∃ xs, Runs K 0 a xs

theorem appendRun {xs ys} (r : Runs H a b xs) (s : Runs H b c ys) :
    Runs H a c (xs ++ ys) := by
  induction r with
  | nil => exact s
  | cons L _ ih => exact .cons L (ih s)

/-- Local problem with arbitrary regular endpoints. The height change is
confined to the open interval and sends the unique critical value to its center. -/
def Elementary (C : Region.{u} d) :=
  ∀ (H : Height C) (a b : ℝ) (p : C.W.X), 0 ≤ a → b ≤ 1 →
    a < H.h p → H.h p < b → IsCritical C.W.smooth H.h p →
    (∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) →
    ∃ (K : Height C) (k q : ℕ), Earlier H K a ∧ above K b = above H b ∧
      Nonempty (Piece K a b k q)

theorem advance (localStep : Elementary C) (H : Height C) (a : ℝ)
    (ha : 0 ≤ a) (reg : ∀ x, H.h x = a → ¬ IsCritical C.W.smooth H.h x)
    (pre : Prefix H a) (hs : (above H a).Nonempty) :
    ∃ (K : Height C) (xs : List Group), Presents K xs := by
  obtain ⟨p,hp,hmin⟩ := leastPoint hs
  have top := belowTop H p hp.1
  have cut : ∃ b : ℝ, H.h p < b ∧ b ≤ 1 ∧
      (∀ x ∈ above H a, x ≠ p → b < H.h x) ∧
      (b = 1 ∨ (above H b).Nonempty) := by
    by_cases h : (above H (H.h p)).Nonempty
    · obtain ⟨y,hy,hm⟩ := leastPoint h
      obtain ⟨b,hb,by'⟩ := exists_between hy.2
      refine ⟨b,hb,(by'.trans (belowTop H y hy.1)).le,?_,.inr ⟨y,hy.1,by'⟩⟩
      intro x hx hn
      by_cases e : x = y
      · exact e.symm ▸ by'
      exact by'.trans (hm x ⟨hx.1,hmin x hx hn⟩ e)
    · exact ⟨1,top,le_rfl,fun x hx hn => False.elim (h ⟨x,hx.1,hmin x hx hn⟩),.inl rfl⟩
  obtain ⟨b,hb,ub,gap,last⟩ := cut
  have only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p := by
    intro x hx hc
    have lt := lt_of_le_of_ne hx.1 (fun e => reg x e.symm hc)
    exact Classical.byContradiction fun hn => (gap x ⟨hc,lt⟩ hn).not_ge hx.2
  obtain ⟨K,k,q,e,fut,⟨P⟩⟩ := localStep H a b p ha ub hp.2 hb hp.1 only
  have ab := hp.2.trans hb
  have pre' : Prefix K b := by
    intro L g
    obtain ⟨xs,r⟩ := pre L (e.trans g ab.le)
    obtain ⟨Q⟩ := g.piece le_rfl P
    exact ⟨_,appendRun r (.cons (.single Q) (.nil b))⟩
  rcases last with rfl | more
  · obtain ⟨xs,r⟩ := pre' K ⟨fun _ _ => rfl,fun _ => Iff.rfl,fun _ _ _ i => i⟩
    exact ⟨K,xs,.inl r⟩
  have reg' : ∀ x, K.h x = b → ¬ IsCritical C.W.smooth K.h x := by
    intro x hx hc
    obtain ⟨z,hz,_,hz'⟩ := P.critical
    have ex := (hz' x ⟨ab.le.trans hx.ge,hx.le⟩).mp hc
    have t := P.time z
    rw [← ex,hx,hz] at t
    simp [QuadraticData.f] at t
    linarith
  have dec : (above K b).ncard < (above H a).ncard := by
    rw [fut]
    exact ncard_lt_ncard ⟨fun _ hx => ⟨hx.1,ab.trans hx.2⟩,
      fun h => hb.not_ge (h hp).2.le⟩ (finiteAbove H a)
  exact advance localStep K b (ha.trans ab.le) reg' pre' (fut.symm ▸ more)
termination_by (above H a).ncard

theorem assemble (localStep : Elementary C) (H : Height C) :
    ∃ (K : Height C) (xs : List Group), Presents K xs := by
  have reg : ∀ x, H.h x = 0 → ¬ IsCritical C.W.smooth H.h x := by
    intro x hx hc
    apply H.interior x hc
    rw [← C.ends,← H.bottom]
    exact .inl hx
  by_cases h : (above H 0).Nonempty
  · exact advance localStep H 0 le_rfl reg (fun K _ => ⟨[],.nil 0⟩) h
  exact ⟨H,[],.inr ⟨rfl,fun x hx hc =>
    h ⟨x,hc,lt_of_le_of_ne hx.1 (fun e => reg x e.symm hc)⟩⟩⟩

open QuadraticData SmoothHandle.Gluing
variable {k q : ℕ} {s : ℝ}

theorem lowWall (hs : 0 < s) :
    IsEmbedding (@Quadratic.low k q s hs) ∧
    ∀ z, matchesAt (wallPlots k q) (ambient Subtype.val) (@Quadratic.low k q s hs) z := by
  constructor
  · letI := Quadratic.sphereCompact k
    letI := Quadratic.diskCompact q
    have cont : Continuous (@Quadratic.low k q s hs) :=
      (Quadratic.bottom_continuous s).subtype_mk _
    exact (cont.isClosedEmbedding fun _ _ e =>
      Quadratic.bottom_injective hs (congrArg Subtype.val e)).isEmbedding
  · intro z n D g x _
    constructor
    · intro h
      exact transfer h isOpen_univ (mem_univ _) (Quadratic.foot_smooth s).contDiffOn .rfl
    · intro h
      exact transfer h isOpen_univ (mem_univ _) (Quadratic.unfoot_smooth s).contDiffOn
        (Eventually.of_forall fun y => Quadratic.unfoot_foot hs ((g y).1.val,(g y).2.val))

theorem highWall (hs : 0 < s) :
    IsEmbedding (@Quadratic.high k q s hs) ∧
    ∀ z, matchesAt (wallPlots q k) (ambient Subtype.val) (@Quadratic.high k q s hs) z := by
  constructor
  · letI := Quadratic.sphereCompact q
    letI := Quadratic.diskCompact k
    have cont : Continuous (@Quadratic.high k q s hs) :=
      (continuous_swap.comp (Quadratic.bottom_continuous s)).subtype_mk _
    exact (cont.isClosedEmbedding fun _ _ e =>
      Quadratic.bottom_injective hs (Prod.swap_injective (congrArg Subtype.val e))).isEmbedding
  · intro z n D g x _
    constructor
    · intro h
      exact transfer h isOpen_univ (mem_univ _)
        ((contDiff_snd.prodMk contDiff_fst).comp (Quadratic.foot_smooth s)).contDiffOn .rfl
    · intro h
      exact transfer h isOpen_univ (mem_univ _)
        ((Quadratic.unfoot_smooth s).comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
        (Eventually.of_forall fun y => Quadratic.unfoot_foot hs ((g y).1.val,(g y).2.val))

/-- The framed inner portion of a piece, before integrating the exterior field. -/
structure Core (H : Height C) (a b : ℝ) (k q : ℕ) (s : ℝ) where
  dim : k + q = d+1
  pos : 0 < s
  inner : block k q s → C.W.X
  emb : IsEmbedding inner
  smooth : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) inner z
  time : ∀ z, H.h (inner z) = a + (b-a)*((f z.val + 1)/2)
  center : ∃ z, z.val = 0 ∧ HasIndex C.W.smooth H.h (inner z) k

namespace Core
variable (B : Core H a b k q s)

def foot := B.inner ∘ Quadratic.low B.pos
def free := B.inner ∘ Quadratic.high B.pos

theorem left : IsEmbedding B.foot ∧ range B.foot ⊆ level H.h a ∧
    ∀ z, matchesAt (wallPlots k q) (charts C.W.smooth) B.foot z := by
  refine ⟨B.emb.comp (lowWall B.pos).1,?_,fun z n D g x hx =>
    ((lowWall B.pos).2 z n D g x hx).trans
      (B.smooth _ n D (Quadratic.low B.pos ∘ g) x rfl)⟩
  rintro _ ⟨p,rfl⟩
  have h := (show bottom s p ∈ {z ∈ block k q s | f z = -1} by
    rw [← Quadratic.bottom_range B.pos]; exact mem_range_self p).2
  change H.h (B.inner (Quadratic.low B.pos p)) = a
  rw [B.time,show (Quadratic.low B.pos p).val = bottom s p from rfl,h]
  ring

theorem right : IsEmbedding B.free ∧ range B.free ⊆ level H.h b ∧
    ∀ z, matchesAt (wallPlots q k) (charts C.W.smooth) B.free z := by
  refine ⟨B.emb.comp (highWall B.pos).1,?_,fun z n D g x hx =>
    ((highWall B.pos).2 z n D g x hx).trans
      (B.smooth _ n D (Quadratic.high B.pos ∘ g) x rfl)⟩
  rintro _ ⟨p,rfl⟩
  have h := (show (bottom s p).swap ∈ {z ∈ block k q s | f z = 1} by
    rw [← Quadratic.top_range B.pos]; exact ⟨p,rfl⟩).2
  change H.h (B.inner (Quadratic.high B.pos p)) = b
  rw [B.time,show (Quadratic.high B.pos p).val = (bottom s p).swap from rfl,h]
  ring

theorem offSide : ∃ r : Radius, ∀ p, p.1.2.val < r.val → C.side p ∉ range B.inner := by
  letI := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q s)
  exact C.escape _ (isCompact_range B.emb.continuous)
end Core

open HandleBlock
variable {p : C.W.X} (L : LocalModel C.W.smooth H.h p k q)

theorem fit : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ block k q s, t • z ∈ L.e.target := by
  have h0 : (0 : QuadraticData.Plane k q) ∈ L.e.target := L.zero ▸ L.e.map_source L.center
  have op := L.e.open_target.preimage
    (show Continuous (fun z : ℝ × QuadraticData.Plane k q => z.1 • z.2) by fun_prop)
  obtain ⟨U,V,o,_,hu,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (Quadratic.compactBlock k q s) op (by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change t = 0 at ht
      change t • z ∈ L.e.target
      rwa [ht,zero_smul])
  exact (o.eventually_mem (hu rfl)).mono fun t ht z hz => h (show (t,z) ∈ U ×ˢ V from ⟨ht,hv hz⟩)

def scaled (t : ℝ) (z : block k q s) := L.e.symm (t • z.val)

theorem scaledCore (hd : k + q = d+1) (hi : HasIndex C.W.smooth H.h p k)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (hf : ∀ z ∈ block k q s, t • z ∈ L.e.target) :
    ∃ B : Core H (H.h p - t^2) (H.h p + t^2) k q s, B.inner = scaled L t := by
  letI := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q s)
  letI := C.W.smooth.topologicalManifold.hausdorff
  have cont : Continuous (scaled (s := s) L t) :=
    L.e.symm.continuousOn.comp_continuous
      (show Continuous (fun z : block k q s => t • z.val) by fun_prop) fun z => hf _ z.property
  have src (z : block k q s) : scaled L t z ∈ L.e.source := L.e.map_target (hf _ z.property)
  have eq (z : block k q s) : L.e (scaled L t z) = t • z.val := L.e.right_inv (hf _ z.property)
  have emb : IsEmbedding (scaled (s := s) L t) := by
    refine (cont.isClosedEmbedding ?_).isEmbedding
    intro z w e
    have h := congrArg L.e e
    rw [eq,eq] at h
    exact Subtype.ext (smul_right_injective _ ht.ne' h)
  refine ⟨⟨hd,hs,scaled L t,emb,?_,?_,?_⟩,rfl⟩
  · intro z n D g x _
    constructor
    · intro h
      have cg := Quadratic.ambientContinuous IsEmbedding.subtypeVal h
      apply (euclideanTest (L := L) (cont.continuousAt.comp cg) (src _)).mpr
      exact transfer h isOpen_univ (mem_univ _)
        ((contDiff_const (c := t)).smul contDiff_id).contDiffOn
        (Eventually.of_forall fun y => (eq (g y)).symm)
    · intro h
      apply transfer ((euclideanTest (L := L) h.1 (src _)).mp h) isOpen_univ (mem_univ _)
        ((contDiff_const (c := t⁻¹)).smul contDiff_id).contDiffOn
      exact Eventually.of_forall fun y => by
        change t⁻¹ • L.e (scaled L t (g y)) = (g y).val
        rw [eq,inv_smul_smul₀ ht.ne']
  · intro z
    rw [L.form _ (src z),eq]
    simp only [Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_pos ht,f]
    ring
  · let z : block k q s := ⟨0,by simp [block,f,r,hs.le]⟩
    have ez : scaled L t z = p := by
      change L.e.symm (t • (0 : QuadraticData.Plane k q)) = p
      rw [smul_zero,← L.zero,L.e.left_inv L.center]
    exact ⟨z,rfl,ez.symm ▸ hi⟩

theorem smallCore (hp : IsCritical C.W.smooth H.h p) (hs : 0 < s) :
    ∃ k q : ℕ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ B : Core H (H.h p - t^2) (H.h p + t^2) k q s, ∃ z, z.val = 0 ∧ B.inner z = p := by
  obtain ⟨c,g,A,hA,hn⟩ := H.morse.2 p hp
  have hi : HasIndex C.W.smooth H.h p (negativeIndex A) := ⟨c,g,A,hA,rfl⟩
  obtain ⟨j,hd,⟨M⟩⟩ := HandleBlock.model ⟨c,g,A,hA,hn⟩ hi (H.interior p hp)
  refine ⟨negativeIndex A,j,?_⟩
  filter_upwards [(fit (s := s) M).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hf ht
  obtain ⟨B,e⟩ := scaledCore M hd hi hs ht hf
  obtain ⟨z,hz,_⟩ := B.center
  refine ⟨B,z,hz,?_⟩
  rw [e,scaled,hz,smul_zero,← M.zero,M.e.left_inv M.center]

/-- Exterior transport, in absolute height coordinates. -/
structure Cylinder (B : Core H a b k q s) where
  move : ↥(level H.h a \ B.foot '' {p | ‖p.2.val‖ < 1}) × Icc a b → C.W.X
  smooth : IsEmbedding move ∧ ∀ z, matchesAt (pair (plotsOn C _) (ambient Subtype.val))
    (charts C.W.smooth) move z
  start : ∀ p, p.2.val = a → move p = p.1.val
  time : ∀ p, H.h (move p) = p.2.val
  cover : range B.inner ∪ range move = slab H.h a b
  meet : ∀ z p, B.inner z = move p ↔ ∃ u : Rim k q,
    z.val = recover (dirs u,2*(p.2.val-a)/(b-a)-1,s) ∧ p.1.val = B.foot (rim u)
  side : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ z, ∀ t : unitInterval, z.1.val = C.side (p,t) →
      ∀ u : unitInterval, z.2.val = u.val → move z = C.side (p,u)

def Core.toPiece (B : Core H a b k q s) (D : Cylinder B)
    (hab : 0 ≤ a ∧ a < b ∧ b ≤ 1)
    (only : ∀ x ∈ slab H.h a b, ∀ y ∈ slab H.h a b,
      IsCritical C.W.smooth H.h x → IsCritical C.W.smooth H.h y → x = y) :
    Piece H a b k q where
  dim := B.dim
  interval := hab
  size := s
  pos := B.pos
  inner := B.inner
  emb := B.emb
  smooth := B.smooth
  time := B.time
  foot := B.foot
  free := B.free
  low p := ⟨_,rfl,rfl⟩
  high p := ⟨_,rfl,rfl⟩
  left := B.left
  right := B.right
  critical := by
    obtain ⟨z,hz,hi⟩ := B.center
    have hmem : B.inner z ∈ slab H.h a b := by rw [← D.cover]; exact .inl (mem_range_self z)
    have hc : IsCritical C.W.smooth H.h (B.inner z) := by
      obtain ⟨i,g,_,hg,_⟩ := hi
      exact ⟨i,g,hg.1⟩
    exact ⟨z,hz,hi,fun x hx => ⟨fun h => only x hx _ hmem h hc,fun e => e.symm ▸ hc⟩⟩
  outer := D.move
  exterior := D.smooth
  start := D.start
  height := D.time
  cover := D.cover
  meet := D.meet
  fixed := by
    obtain ⟨r,hr⟩ := B.offSide
    obtain ⟨w,hw⟩ := D.side
    refine ⟨min r (min w H.width),fun p hp t ht => ?_⟩
    change p.2.val < min r.val (min w.val H.width.val) at hp
    simp only [lt_min_iff] at hp
    let v : unitInterval := ⟨a,hab.1,hab.2.1.le.trans hab.2.2⟩
    have mem : C.side (p,v) ∈ level H.h a \ B.foot '' {z | ‖z.2.val‖ < 1} := by
      refine ⟨(H.side p hp.2.2 v).1,?_⟩
      rintro ⟨z,_,e⟩
      exact hr (p,v) hp.1 ⟨_,e⟩
    refine ⟨hr (p,t) hp.1,⟨⟨_,mem⟩,⟨_,ht⟩⟩,hw p hp.2.1 _ v rfl t rfl,?_⟩
    intro u hu
    exact congrArg (fun i => C.side (p,i)) (Subtype.ext hu.symm)

namespace Core
variable (B : Core H a b k q s)

def outside := slab H.h a b \ B.inner '' {z | r z.val < s}
abbrev base := level H.h a \ B.foot '' {p | ‖p.2.val‖ < 1}

theorem rimBase (u : Rim k q) : B.foot (rim u) ∈ B.base := by
  refine ⟨B.left.2.1 (mem_range_self _),?_⟩
  rintro ⟨p,hp,e⟩
  have := B.left.1.injective e
  subst p
  exact (lt_irrefl (1:ℝ)) (by simpa [rim,u.2.property] using hp)

theorem radial_eq (B : Core H a b k q s) (z : block k q s) :
    r z.val = s ↔ ∃ u : Rim k q, z.val = recover (dirs u, f z.val, s) := by
  constructor
  · intro h
    obtain ⟨hx,hy,e⟩ := Quadratic.recover_coords z.val (h.symm ▸ B.pos)
    let u : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
    refine ⟨u,?_⟩
    exact e.symm.trans (congrArg (fun v => recover (dirs u, f z.val, v)) h)
  · rintro ⟨u,e⟩
    exact (congrArg r e).trans (congrArg (fun w => w.2.2)
      (Quadratic.coords_recover u (f z.val) s B.pos))

theorem seam (hab : a < b)
    (m : ↥B.base × Icc a b → C.W.X)
    (inj : Function.Injective m)
    (time : ∀ p, H.h (m p) = p.2.val)
    (out : ∀ p, m p ∈ B.outside)
    (along : ∀ (u : Rim k q) (t : Icc a b) (z : block k q s),
      z.val = recover (dirs u,2*(t.val-a)/(b-a)-1,s) →
      m (⟨_,B.rimBase u⟩,t) = B.inner z)
    (z : block k q s) (p : ↥B.base × Icc a b) :
    B.inner z = m p ↔ ∃ u : Rim k q,
      z.val = recover (dirs u,2*(p.2.val-a)/(b-a)-1,s) ∧ p.1.val = B.foot (rim u) := by
  constructor
  · intro e
    have hr := le_antisymm z.property.2 (le_of_not_gt fun lt => (out p).2 ⟨z,lt,e⟩)
    obtain ⟨u,hu⟩ := B.radial_eq z |>.mp hr
    have ht : f z.val = 2*(p.2.val-a)/(b-a)-1 := by
      rw [← time p,← e,B.time]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    rw [ht] at hu
    have eq := inj ((along u p.2 z hu).trans e)
    exact ⟨u,hu,congrArg (fun w => w.1.val) eq.symm⟩
  · rintro ⟨u,hu,he⟩
    have eq : p = (⟨_,B.rimBase u⟩,p.2) := Prod.ext (Subtype.ext he) rfl
    exact (along u p.2 z hu).symm.trans (congrArg m eq.symm)

end Core

theorem withoutCritical (H : Height C) (h : ∀ x, ¬ IsCritical C.W.smooth H.h x) :
    Presents H [] := .inr ⟨rfl,fun x _ => h x⟩


/-- Keep the physical radius invariant independent of the slab thickness.
This permits a fixed exterior field and a uniform time of existence. -/
theorem physicalFit :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ z ∈ block k q (R / t^4), t • z ∈ L.e.target := by
  have h0 : (0 : QuadraticData.Plane k q) ∈ L.e.target := L.zero ▸ L.e.map_source L.center
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp L.e.open_target 0 h0
  let δ := ε^2/2
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ^2,by positivity,?_⟩
  have h : ∀ᶠ t : ℝ in 𝓝 0, t^2 < δ :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).eventually_mem (by simpa using hd)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht tp
  change 0 < t at tp
  intro z hz
  let x := ‖(t • z).1‖^2
  let y := ‖(t • z).2‖^2
  have ex : x = t^2 * ‖z.1‖^2 := by
    simp [x,norm_smul,Real.norm_eq_abs,abs_of_pos tp,mul_pow]
  have ey : y = t^2 * ‖z.2‖^2 := by
    simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos tp,mul_pow]
  have xy : x * y ≤ δ^2 := by
    rw [ex,ey]
    calc
      _ = r z * t^4 := by unfold r; ring
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < t^4)).mp hz.2
  have dif : y - x = t^2 * f z := by rw [ex,ey]; unfold f; ring
  have lo := mul_le_mul_of_nonneg_left hz.1.1 (sq_nonneg t)
  have hi := mul_le_mul_of_nonneg_left hz.1.2 (sq_nonneg t)
  have small : x ≤ δ ∨ y ≤ δ := by
    by_contra! hn
    exact xy.not_gt (by rw [sq]; exact mul_lt_mul hn.1 hn.2.le hd (hd.trans hn.1).le)
  have bounds : x < ε^2 ∧ y < ε^2 := by
    have e : ε^2 = δ + δ := by unfold δ; ring
    rcases small with h | h <;> constructor <;> linarith
  apply hε
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 he.le bounds.1,lt_of_pow_lt_pow_left₀ 2 he.le bounds.2⟩

open Transport
namespace Core
variable (B : Core H a b k q s)

theorem strictLow (B : Core H a b k q s) (w : Wall k q) :
    r (bottom s w) < s ↔ ‖w.2.val‖ < 1 := by
  let v := radius (-1) s
  have hv : 0 < v := Quadratic.radius_pos _ B.pos
  have eq : (1 + v^2)*v^2 = s := Quadratic.radius_equation B.pos
  let y := v • w.2.val
  have hy : ‖y‖ = v * ‖w.2.val‖ := by
    rw [show y = v • w.2.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hv]
  have hx : ‖(bottom s w).1‖^2 = 1 + ‖y‖^2 := by
    change ‖Real.sqrt (1 + ‖y‖^2) • w.1.val‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),w.1.property,
      mul_one,Real.sq_sqrt (by positivity)]
  unfold r
  rw [hx]
  change (1 + ‖y‖^2)*‖y‖^2 < s ↔ _
  constructor
  · intro h
    refine lt_of_le_of_ne w.2.property (fun e => ?_)
    rw [hy,e,mul_one,eq] at h
    exact lt_irrefl _ h
  · intro h
    have hlt : ‖y‖ < v := hy.trans_lt (mul_lt_of_lt_one_right hv h)
    have sq : ‖y‖^2 < v^2 := by gcongr
    rw [← eq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show 1 + ‖y‖^2 ≤ 1 + v^2 by linarith) (sq_nonneg _)) (mul_lt_mul_of_pos_left sq (by positivity))

theorem base_iff (hab : a < b) {x : C.W.X} (hx : H.h x = a) :
    x ∈ B.base ↔ x ∈ B.outside := by
  constructor
  · intro h
    refine ⟨⟨hx.ge,hx.le.trans hab.le⟩,?_⟩
    rintro ⟨z,hz,e⟩
    have ht := (B.time z).symm.trans ((congrArg H.h e).trans hx)
    have neg : f z.val = -1 := by
      have eq : (b-a)*((f z.val + 1)/2) = 0 := by linarith
      have := (mul_eq_zero.mp eq).resolve_left (sub_pos.mpr hab).ne'
      linarith
    obtain ⟨w,hw⟩ := show z.val ∈ range (@bottom k q s) by
      rw [Quadratic.bottom_range B.pos]; exact ⟨z.property,neg⟩
    exact h.2 ⟨w,(B.strictLow w).mp (hw.symm ▸ hz),
      (congrArg B.inner (show Quadratic.low B.pos w = z from Subtype.ext hw)).trans e⟩
  · intro h
    refine ⟨hx,?_⟩
    rintro ⟨w,hw,e⟩
    exact h.2 ⟨Quadratic.low B.pos w,(B.strictLow w).mpr hw,e⟩

theorem inSlab (hab : a < b) : range B.inner ⊆ slab H.h a b := by
  rintro _ ⟨z,rfl⟩
  change H.h (B.inner z) ∈ Icc a b
  rw [B.time]
  constructor <;> nlinarith [z.property.1.1,z.property.1.2]

/-- A uniform time window is only needed at points of the exterior. -/
structure Motion (B : Core H a b k q s) where
  m : C.W.X → ℝ → C.W.X
  width : ℝ
  big : b-a < width
  stay : ∀ x, m x (H.h x) = x
  win : ∀ x ∈ B.outside, Window C H.h m width x
  along : ∀ (u : Rim k q) (t : Icc a b) (z : block k q s),
      z.val = recover (dirs u,2*(t.val-a)/(b-a)-1,s) →
      m (B.foot (rim u)) t.val = B.inner z
  side : ∃ w : Radius, ∀ p, p.1.2.val < w.val → ∀ t : unitInterval,
      m (C.side p) t.val = C.side (p.1,t)

namespace Motion
variable {B : Core H a b k q s} (D : Motion B)

theorem nearTime {x : C.W.X} (hx : x ∈ B.outside) {t : ℝ} (ht : t ∈ Icc a b) :
    near D.width (H.h x) t := by
  constructor <;> linarith [D.big,hx.1.1,hx.1.2,ht.1,ht.2]

theorem time (ha : 0 ≤ a) (hb : b ≤ 1) {x : C.W.X} (hx : x ∈ B.outside)
    {t : ℝ} (ht : t ∈ Icc a b) : H.h (D.m x t) = t :=
  (D.win x hx).time _ (Icc_subset_Icc ha hb ht) (D.nearTime hx ht)

theorem back (ha : 0 ≤ a) (hb : b ≤ 1) {x : C.W.X} (hx : x ∈ B.outside)
    {t : ℝ} (ht : t ∈ Icc a b) : D.m (D.m x t) (H.h x) = x := by
  have n := D.nearTime hx ht
  exact ((D.win x hx).comp _ (Icc_subset_Icc ha hb ht) _ (H.bounds x)
    n (D.nearTime hx hx.1) ⟨n.2,n.1⟩).trans (D.stay x)

variable (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)

include hab in
theorem normTime {t : ℝ} (ht : t ∈ Icc a b) :
    2*(t-a)/(b-a)-1 ∈ Icc (-1:ℝ) 1 := by
  have pos := sub_pos.mpr hab
  constructor
  · linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sub_nonneg.mpr ht.1)) pos.le]
  · have h : 2*(t-a)/(b-a) ≤ 2 := (div_le_iff₀ pos).mpr (by linarith [ht.2])
    linarith

include ha hb hab in
theorem fromFoot (u : Rim k q) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ z : block k q s, D.m (B.foot (rim u)) t = B.inner z ∧ r z.val = s := by
  let T := 2*(t-a)/(b-a)-1
  let w := recover (dirs u,T,s)
  have eq := Quadratic.coords_recover u T s B.pos
  have e : r w = s := congrArg (fun v => v.2.2) eq
  have f' : f w = T := congrArg (fun v => v.2.1) eq
  let z : block k q s := ⟨w,f'.symm ▸ normTime hab ht,e.le⟩
  exact ⟨z,D.along u ⟨t,ht⟩ z rfl,e⟩

include ha hb hab in
theorem fromRim (z : block k q s) (hz : r z.val = s) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ w : block k q s, D.m (B.inner z) t = B.inner w ∧ r w.val = s := by
  obtain ⟨u,hu⟩ := (B.radial_eq z).mp hz
  have hx := B.inSlab hab (mem_range_self z)
  have he : f z.val = 2*(H.h (B.inner z)-a)/(b-a)-1 := by
    rw [B.time]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  rw [he] at hu
  have em := D.along u ⟨_,hx⟩ z hu
  have foot := (B.base_iff hab (B.left.2.1 (mem_range_self (rim u)))).mp (B.rimBase u)
  obtain ⟨w,e,rw'⟩ := D.fromFoot ha hb hab u ht
  refine ⟨w,?_,rw'⟩
  have cmp := (D.win _ foot).comp _ (H.bounds (B.inner z)) _ (Icc_subset_Icc ha hb ht)
    (D.nearTime foot hx) (D.nearTime foot ht)
    (by constructor <;> linarith [D.big,hx.1,hx.2,ht.1,ht.2])
  exact (congrArg (fun v => D.m v t) em.symm).trans (cmp.trans e)

include ha hb hab in
theorem preserve
    (op : ∃ U : Set C.W.X, IsOpen U ∧ U ∩ slab H.h a b = B.inner '' {z | r z.val < s})
    {x : C.W.X} (hx : x ∈ B.outside) {t : ℝ} (ht : t ∈ Icc a b) :
    D.m x t ∈ B.outside := by
  have mem (v : ℝ) (hv : v ∈ Icc a b) : D.m x v ∈ slab H.h a b := by
    change H.h (D.m x v) ∈ Icc a b
    rw [D.time ha hb hx hv]
    exact hv
  refine ⟨mem t ht,?_⟩
  by_cases h : x ∈ range B.inner
  · obtain ⟨z,rfl⟩ := h
    have hz := le_antisymm z.property.2 (le_of_not_gt fun h => hx.2 ⟨z,h,rfl⟩)
    obtain ⟨w,hw,he⟩ := D.fromRim ha hb hab z hz ht
    rintro ⟨v,hv,eq⟩
    have := B.emb.injective (eq.trans hw)
    subst v
    exact he.not_lt hv
  have avoid (v : ℝ) (hv : v ∈ Icc a b) (z : block k q s) (e : B.inner z = D.m x v) :
      r z.val < s := by
    refine lt_of_le_of_ne z.property.2 fun eq => ?_
    obtain ⟨w,hw,_⟩ := D.fromRim ha hb hab z eq hx.1
    rw [e,D.back ha hb hx hv] at hw
    exact h ⟨w,hw.symm⟩
  let path : Icc a b → C.W.X := fun v => D.m x v.val
  have cp : Continuous path := by
    let g : C.W.X × Icc a b → C.W.X := fun y => D.m x y.2.val
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun z =>
      (D.win _ hx).cont (fun _ => x) (fun y => y.2.val) z rfl continuousAt_const
        (by fun_prop) (Eventually.of_forall fun y => Icc_subset_Icc ha hb y.2.property)
        (D.nearTime hx z.2.property)
    exact cg.comp (show Continuous (fun y : Icc a b => (x,y)) by fun_prop)
  letI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have conn : IsPreconnected (range path) := isPreconnected_range cp
  obtain ⟨U,o,eq⟩ := op
  letI := C.W.smooth.topologicalManifold.hausdorff
  letI := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q s)
  have cl : IsClosed (range B.inner) := (isCompact_range B.emb.continuous).isClosed
  intro bad
  rw [← eq] at bad
  have cov : range path ⊆ (range B.inner)ᶜ ∪ U := by
    rintro _ ⟨v,rfl⟩
    by_cases e : path v ∈ range B.inner
    · obtain ⟨z,ez⟩ := e
      have m : path v ∈ B.inner '' {z | r z.val < s} :=
        ⟨z,avoid _ v.property z ez,ez⟩
      rw [← eq] at m
      exact .inr m.1
    exact .inl e
  obtain ⟨y,⟨v,rfl⟩,hn,hu⟩ := conn _ _ cl.isOpen_compl o cov
    ⟨x,⟨⟨_,hx.1⟩,D.stay x⟩,h⟩ ⟨_,⟨⟨t,ht⟩,rfl⟩,bad.1⟩
  have m : path v ∈ U ∩ slab H.h a b := ⟨hu,mem _ v.property⟩
  rw [eq] at m
  exact hn (image_subset_range _ _ m)

def cylinder (D : Motion B) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (op : ∃ U : Set C.W.X, IsOpen U ∧ U ∩ slab H.h a b = B.inner '' {z | r z.val < s}) :
    Cylinder B := by
  let j := fun w : ↥B.base × Icc a b => D.m w.1.val w.2.val
  have lo : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have base (w : ↥B.base × Icc a b) : w.1.val ∈ B.outside :=
    (B.base_iff hab w.1.property.1).mp w.1.property
  have out (w) : j w ∈ B.outside := D.preserve ha hb hab op (base w) w.2.property
  have tm (w) : H.h (j w) = w.2.val := D.time ha hb (base w) w.2.property
  have ret (w) : D.m (j w) a = w.1.val := by
    have e := D.back ha hb (base w) w.2.property
    rwa [show H.h w.1.val = a from w.1.property.1] at e
  have start (x : ↥B.outside) : D.m x.val a ∈ B.base :=
    (B.base_iff hab (D.time ha hb x.property lo)).mpr (D.preserve ha hb hab op x.property lo)
  let E : (↥B.base × Icc a b) ≃ₜ ↥B.outside := {
    toFun w := ⟨j w,out w⟩
    invFun x := (⟨_,start x⟩,⟨_,x.property.1⟩)
    left_inv w := Prod.ext (Subtype.ext (ret w)) (Subtype.ext (tm w))
    right_inv x := Subtype.ext (D.back ha hb x.property lo)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun w =>
        (D.win _ (base w)).cont (fun y => y.1.val) (fun y => y.2.val) w rfl
          (by fun_prop) (by fun_prop)
          (Eventually.of_forall fun y => Icc_subset_Icc ha hb y.2.property)
          (D.nearTime (base w) w.2.property)
    continuous_invFun := by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact continuous_iff_continuousAt.mpr fun x =>
          (D.win _ x.property).cont Subtype.val (fun _ => a) x rfl
            continuous_subtype_val.continuousAt continuousAt_const
            (Eventually.of_forall fun _ => Icc_subset_Icc ha hb lo) (D.nearTime x.property lo)
      · exact ((RegularSlab.scalarContinuous H.morse.1).comp continuous_subtype_val).subtype_mk _ }
  have emb : IsEmbedding j := IsEmbedding.subtypeVal.comp E.isEmbedding
  refine ⟨j,⟨emb,?_⟩,?_,tm,?_,B.seam hab j emb.injective tm out D.along,?_⟩
  · intro w n S g x _
    constructor
    · rintro ⟨hg,ht⟩
      exact (D.win _ (base (g x))).plot (fun y => (g y).1.val) (fun y => (g y).2.val)
        x rfl hg ht (Eventually.of_forall fun y => Icc_subset_Icc ha hb (g y).2.property)
        (D.nearTime (base _) (g x).2.property)
    · intro hg
      have ht' := RegularSlab.scalarPlot H.morse.1 hg
      simp only [Function.comp_def,tm] at ht'
      refine ⟨?_,ht'⟩
      change charts C.W.smooth S (fun y => (g y).1.val) x
      have h := (D.win _ (out (g x))).plot (j ∘ g) (fun _ => a) x rfl hg
        ⟨univ,isOpen_univ,mem_univ _,fun _ => a,contDiffOn_const,EventuallyEq.rfl⟩
        (Eventually.of_forall fun _ => Icc_subset_Icc ha hb lo) (D.nearTime (out _) lo)
      simpa only [Function.comp_apply,ret] using h
  · intro w hw
    exact (congrArg (D.m w.1.val) (hw.trans (show H.h w.1.val = a from w.1.property.1).symm)).trans
      (D.stay _)
  · have e : range j = B.outside := by
      change range (Subtype.val ∘ E) = _
      rw [range_comp,E.surjective.range_eq,image_univ,Subtype.range_val]
    rw [e]
    refine subset_antisymm (union_subset (B.inSlab hab) sdiff_subset) ?_
    intro x hx
    by_cases h : x ∈ range B.inner
    · exact Or.inl h
    exact Or.inr ⟨hx,fun m => h (image_subset_range _ _ m)⟩
  · obtain ⟨w,hw⟩ := D.side
    refine ⟨w,fun p hp z t e u hu => ?_⟩
    unfold j
    rw [e,hu]
    exact hw (p,t) hp u

end Motion
end Core

namespace Physical
variable {R t : ℝ}

def tube (R : ℝ) := L.e.source ∩ {x | r (L.e x) < R}

theorem openTube (R : ℝ) : IsOpen (tube L R) :=
  L.e.continuousOn.isOpen_inter_preimage L.e.open_source
    (isOpen_lt (show Continuous (@r k q) by unfold r; fun_prop) continuous_const)

theorem center (hR : 0 < R) : p ∈ tube L R :=
  ⟨L.center,by change r (L.e p) < R; simp [L.zero,r,hR]⟩

theorem rescaleF (t : ℝ) (z : QuadraticData.Plane k q) : f (t • z) = t^2 * f z := by
  simp only [f,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem rescaleR (t : ℝ) (z : QuadraticData.Plane k q) : r (t • z) = r z * t^4 := by
  simp only [r,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem interiorEq (ht : 0 < t)
    (hf : ∀ z ∈ block k q (R / t^4), t • z ∈ L.e.target)
    (B : Core H (H.h p - t^2) (H.h p + t^2) k q (R / t^4)) (e : B.inner = scaled L t) :
    tube L R ∩ slab H.h (H.h p - t^2) (H.h p + t^2) =
      B.inner '' {z | r z.val < R / t^4} := by
  have t4 : 0 < t^4 := by positivity
  have t2 : 0 < t^2 := by positivity
  ext x
  constructor
  · rintro ⟨⟨hx,hR⟩,lo,hi⟩
    let z := t⁻¹ • L.e x
    have ez : t • z = L.e x := smul_inv_smul₀ ht.ne' _
    have hr : r z < R / t^4 := by
      rw [lt_div_iff₀ t4,← rescaleR,ez]
      exact hR
    have h : H.h x = H.h p + t^2 * f z := by
      rw [← rescaleF,ez,L.form x hx]
      unfold f
      ring
    have hz : f z ∈ Icc (-1:ℝ) 1 := by
      constructor
      · apply le_of_mul_le_mul_left _ t2
        linarith
      · apply le_of_mul_le_mul_left _ t2
        linarith
    refine ⟨⟨z,hz,hr.le⟩,hr,?_⟩
    rw [e]
    exact (congrArg L.e.symm ez).trans (L.e.left_inv hx)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,B.inSlab (by linarith) (mem_range_self z)⟩
    rw [e]
    have hp := hf _ z.property
    refine ⟨L.e.map_target hp,?_⟩
    change r (L.e (L.e.symm (t • z.val))) < R
    rw [L.e.right_inv hp,rescaleR]
    exact (lt_div_iff₀ t4).mp hz

/-- Use compactness only off a fixed tube and a smaller product strip.
The time bound consequently works for every thinner centered slab. -/
theorem uniformOutside {w : Radius} {m : C.W.X → ℝ → C.W.X}
    (side : ∀ y, y.1.2.val < w.val → ∀ v : unitInterval, m (C.side y) v.val = C.side (y.1,v))
    (loc : ∀ x ∈ core C H.h, ∃ ε : Radius, ∀ᶠ y in 𝓝 x, Window C H.h m ε.val y)
    (hR : 0 < R) (ha : 0 < a) (hb : b < 1)
    (only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) :
    ∃ δ : Radius, ∀ x ∈ slab H.h a b, x ∉ tube L R → Window C H.h m δ.val x := by
  let v := min w H.width
  let K := (C.side '' {y | y.1.2.val < v.val})ᶜ ∩ slab H.h a b ∩ (tube L R)ᶜ
  have ck : IsCompact K := ((C.compact v).inter_right
    (isClosed_Icc.preimage (RegularSlab.scalarContinuous H.morse.1))).inter_right
      (openTube L R).isClosed_compl
  let U := fun ε : Radius => interior {x | Window C H.h m ε.val x}
  have cov : K ⊆ ⋃ ε, U ε := by
    intro x hx
    have reg : x ∈ core C H.h := by
      refine ⟨fun h => hx.2 ((only x hx.1.2 h).symm ▸ center L hR),?_⟩
      rw [← C.ends,← H.bottom,← H.top]
      exact fun h => h.elim (ha.trans_le hx.1.2.1).ne' (hx.1.2.2.trans_lt hb).ne
    obtain ⟨ε,h⟩ := loc x reg
    exact mem_iUnion.mpr ⟨ε,mem_interior_iff_mem_nhds.mpr h⟩
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    exact ⟨min i j,interior_mono (fun _ h => Window.shrink h (show min i j ≤ i from min_le_left _ _)),
      interior_mono (fun _ h => Window.shrink h (show min i j ≤ j from min_le_right _ _))⟩
  letI : Nonempty Radius := ⟨v⟩
  obtain ⟨ε,hε⟩ := ck.elim_directed_cover U (fun _ => isOpen_interior) cov dir
  refine ⟨ε,fun x hx ht => ?_⟩
  by_cases h : x ∈ C.side '' {y | y.1.2.val < v.val}
  · obtain ⟨y,hy,rfl⟩ := h
    exact (sideWindow (r := v) (fun z hz =>
      (H.side z.1 (hz.trans_le (min_le_right w.val H.width.val)) z.2).1)
      (fun z hz => side z (hz.trans_le (min_le_left w.val H.width.val))) y hy).shrink ε.property.2.le
  exact interior_subset (hε ⟨⟨h,hx⟩,ht⟩)

end Physical

namespace Radial
open scoped ContDiff
open QuadraticData
def slide (v : QuadraticData.Plane k q × ℝ) :=
  recover ((QuadraticData.coords v.1).1,f v.1 + v.2,r v.1)

theorem slideZero (z : QuadraticData.Plane k q) (hz : 0 < r z) :
    slide (z,0) = z := by
  simp only [slide,add_zero]
  exact (Quadratic.recover_coords z hz).2.2

theorem slideSmooth :
    ContDiffOn ℝ ∞ (@slide k q) {v | 0 < r v.1} := by
  have sc := (Quadratic.smooth_coords k q).comp
    (contDiff_fst.contDiffOn (s := {v : QuadraticData.Plane k q × ℝ | 0 < r v.1}))
    (fun _ h => h)
  exact (Quadratic.smooth_recover k q).comp
    (sc.fst.prodMk ((sc.snd.fst.add contDiff_snd.contDiffOn).prodMk sc.snd.snd)) (fun _ h => h)

def annulus := L.e.source ∩ {x | 0 < r (L.e x)}

theorem openAnnulus : IsOpen (annulus L) :=
  L.e.continuousOn.isOpen_inter_preimage L.e.open_source
    (isOpen_lt continuous_const (show Continuous (@r k q) by unfold r; fun_prop))

variable {χ : C.W.X → ℝ} (A : InteriorField C H.h)

theorem timePlots (sc : IsSmoothReal C.W.smooth χ)
    {n : ℕ} {S : Set (ModelData.Euclidean n)} {g : S → C.W.X} {t : S → ℝ} {x : S}
    (hg : charts C.W.smooth S g x) (ht : ambient id S t x) :
    ambient id S (fun y => χ (g y)*t y) x ∧
    ambient id S (fun y => (1-χ (g y))*t y) x := by
  obtain ⟨U,o,u,G,dG,eG⟩ := RegularSlab.scalarPlot sc hg
  obtain ⟨V,v,w,T,dT,eT⟩ := ht
  have a := dG.mono (inter_subset_left (t := V))
  have b := dT.mono (inter_subset_right (s := U))
  refine ⟨⟨_,o.inter v,⟨u,w⟩,_,a.mul b,?_⟩,
    ⟨_,o.inter v,⟨u,w⟩,_,(contDiffOn_const (c := (1:ℝ)) |>.sub a).mul b,?_⟩⟩
  · filter_upwards [eG,eT] with y i j
    exact congrArg₂ (· * ·) i j
  · filter_upwards [eG,eT] with y i j
    exact congrArg₂ (· * ·) (congrArg (1-·) i) j

/-- A local radial translation extended by zero elapsed time off its support. -/
theorem shift (sc : IsSmoothReal C.W.smooth χ)
    (supp : ModelData.sectionSupport χ ⊆ annulus L) :
    ∃ Q : Shift A.E, (∀ x, χ x.val = 0 → ∀ t, Q.q x t = x) ∧
    ∀ x y : core C H.h, χ x.val = 1 → y.val ∈ L.e.source →
      ∀ t, slide (L.e x.val,t) = L.e y.val → Q.q x t = y := by
  classical
  let W := core C H.h
  let b := fun (x : W) t => slide (L.e x.val,χ x.val*t)
  let m := fun (x : W) t => L.e.symm (b x t)
  let Q := fun (x : W) t => if h : x.val ∈ annulus L ∧ m x t ∈ W then
    (⟨m x t,h.2⟩ : W) else x
  have lift (x : W) t (hx : x.val ∈ annulus L) (h : m x t ∈ W) :
      (Q x t).val = m x t := by simp only [Q,dite_eq_left (And.intro hx h)]
  have same (x : W) t (h : χ x.val*t = 0) : Q x t = x := by
    unfold Q
    split
    · next he =>
      exact Subtype.ext (show m x t = x.val by
        unfold m b; rw [h,slideZero _ he.1.2,L.e.left_inv he.1.1])
    · rfl
  refine ⟨⟨Q,fun x => same x 0 (mul_zero _),?_⟩,fun x h t => same x t (by rw [h,zero_mul]),?_⟩
  swap
  · intro x y h hy t e
    have hx := supp (subset_closure (show χ x.val ≠ 0 by rw [h]; norm_num))
    have eq : m x t = y.val := by unfold m b; rw [h,one_mul,e,L.e.left_inv hy]
    exact Subtype.ext ((lift _ _ hx (by rw [eq]; exact y.property)).trans eq)
  intro n S g t z hg ht tz
  have cg : charts C.W.smooth S (fun y => (g y).val) z := (A.plots S g z).mp hg
  apply (A.plots S _ z).mpr
  by_cases hz : (g z).val ∈ annulus L
  · have ht' := (timePlots (C := C) sc cg ht).1
    have he := (euclideanTest (L := L) cg.1 hz.1).mp cg
    let v := fun y => (L.e (g y).val,χ (g y).val*t y)
    have hv : ambient id S v z := (Quadratic.ambientPair v).mpr ⟨he,ht'⟩
    have hb : ambient id S (fun y => b (g y) (t y)) z := by
      apply transfer hv (isOpen_lt continuous_const
        (show Continuous (fun w : QuadraticData.Plane k q × ℝ => r w.1) by unfold r; fun_prop))
        hz.2 slideSmooth
      exact EventuallyEq.rfl
    have eq : b (g z) (t z) = L.e (g z).val := by unfold b; rw [tz,mul_zero,slideZero _ hz.2]
    have em : m (g z) (t z) = (g z).val := by unfold m; rw [eq,L.e.left_inv hz.1]
    have cb : ContinuousAt (fun y => b (g y) (t y)) z := ambientContinuous hb
    have tgt : b (g z) (t z) ∈ L.e.target := eq.symm ▸ L.e.map_source hz.1
    have cm : ContinuousAt (fun y => m (g y) (t y)) z := (L.e.symm.continuousAt tgt).comp (f := fun y => b (g y) (t y)) cb
    have ok : m (g z) (t z) ∈ W := em.symm ▸ (g z).property
    have hq : (fun y => (Q (g y) (t y)).val) =ᶠ[𝓝 z] fun y => m (g y) (t y) := by
      filter_upwards [cg.1.eventually ((openAnnulus L).mem_nhds hz),
        cm.eventually ((coreOpen H.morse.1).mem_nhds ok)] with y i j
      exact lift _ _ i j
    apply plot_congr (C := C) _ hq.symm
    apply (euclideanTest (L := L) cm (em.symm ▸ hz.1)).mpr
    apply transfer hb isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    filter_upwards [cb.eventually (L.e.open_target.mem_nhds tgt)] with y hy
    exact (L.e.right_inv hy).symm
  · apply plot_congr (C := C) cg
    have h : (g z).val ∉ ModelData.sectionSupport χ := fun h => hz (supp h)
    filter_upwards [cg.1.eventually (isClosed_closure.isOpen_compl.mem_nhds h)] with y hy
    have e : χ (g y).val = 0 := by by_contra ne; exact hy (subset_closure ne)
    exact congrArg Subtype.val (same (g y) (t y) (by rw [e,zero_mul])).symm


/-- Combine a radial displacement at the compact rim with marked motion
near the ends and the side. The correction to unit speed vanishes on both. -/
theorem combine {K : Set C.W.X} (ck : IsCompact K) (sub : K ⊆ annulus L ∩ core C H.h) :
    ∃ (w : Radius) (Q : Shift A.E), Strips C H.h w ∧ (corrected A Q).Adapted w ∧
      ∀ x y : core C H.h, x.val ∈ K → y.val ∈ L.e.source →
        ∀ t, slide (L.e x.val,t) = L.e y.val → Q.q x t = y := by
  obtain ⟨χ,⟨sc,_,⟨V,_,kv,one⟩,supp⟩,compact⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth K _
      ck ((openAnnulus L).inter (coreOpen H.morse.1)) sub
  obtain ⟨R,rz,rr⟩ := shift L A sc (supp.trans inter_subset_left)
  obtain ⟨i,ei⟩ := C.escape _ compact
  obtain ⟨j,ej⟩ := gap H.morse.1 H.bounds H.bottom H.top compact (fun _ hx => (supp hx).2.2)
  have low (p) (hp : p.2.val < H.width.val) : H.h (C.left.j p) = p.2.val :=
    ((H.ends ⟨p.2.val,p.2.property.1,(hp.trans H.width.property.2).le⟩ hp).1 p.1 p.2 rfl).1
  have high (p) (hp : p.2.val < H.width.val) : H.h (C.right.j p) = 1-p.2.val :=
    ((H.ends ⟨p.2.val,p.2.property.1,(hp.trans H.width.property.2).le⟩ hp).2 p.1 p.2 rfl).1
  obtain ⟨a,ha,S⟩ := stripsExist (C := C) (f := H.h) (r := H.width) low high
    (fun p hp => (H.side p.1 hp p.2).1)
  obtain ⟨b,c,hb,sm,o,z,reg⟩ := cutoff S H.morse.1 H.bounds H.bottom H.top H.finite H.interior
  obtain ⟨P,resp⟩ := shiftExists A S H.morse.1 H.bounds H.bottom H.top hb sm o z
  let w := min b (min i j)
  have wb : w ≤ b := min_le_left _ _
  have wi : w.val ≤ i.val := le_trans (min_le_right b (min i j)) (min_le_left i j)
  have wj : w.val ≤ j.val := le_trans (min_le_right b (min i j)) (min_le_right i j)
  have wh : w ≤ H.width := wb.trans (hb.trans ha)
  have zero (x) (hx : x ∈ zone C w) : χ x = 0 := by
    by_contra h
    have sup : x ∈ ModelData.sectionSupport χ := subset_closure h
    obtain ⟨le,ge⟩ := ej x sup
    rcases hx with ((⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)
    · rw [low _ (lt_of_lt_of_le hp wh)] at le
      exact (wj.trans le).not_gt hp
    · rw [high _ (lt_of_lt_of_le hp wh),sub_sub_cancel] at ge
      exact (wj.trans ge).not_gt hp
    · exact ei p (lt_of_lt_of_le hp wi) sup
  let Q : Shift A.E := {
    q := fun x t => P.q (R.q x t) ((1-χ x.val)*t)
    zero := fun x => by rw [mul_zero,P.zero,R.zero]
    plot := by
      intro n D g t x hg ht hx
      exact P.plot (fun y => R.q (g y) (t y)) (fun y => (1-χ (g y).val)*t y) x
        (R.plot g t x hg ht hx)
        (timePlots (C := C) sc (g := fun y => (g y).val) ((A.plots D g x).mp hg) ht).2
        (by rw [hx,mul_zero]) }
  have resp' : Respects A Q w := by
    intro x y t h
    have e : x.val ∈ zone C w ∧ Marked C b x.val t y.val := by
      generalize x.val = X, y.val = Y at *
      cases h with
      | low u v l hv hl => exact ⟨.inl (.inl ⟨_,hv,rfl⟩),.low u v l (hv.trans_le wb) (hl.trans_le wb)⟩
      | high u v l hv hl => exact ⟨.inl (.inr ⟨_,hv,rfl⟩),.high u v l (hv.trans_le wb) (hl.trans_le wb)⟩
      | vertical p hp v l => exact ⟨.inr ⟨_,hp,rfl⟩,.vertical p (hp.trans_le wb) v l⟩
    simp only [Q,rz x (zero _ e.1),zero _ e.1,sub_zero,one_mul]
    exact resp _ _ _ e.2
  have D := S.shrink (wb.trans hb)
  refine ⟨w,Q,D,adapted A Q resp' D H.bounds H.bottom H.top
    (fun x hx => reg x (hx.imp (fun h => h.trans_le wb) (fun h => h.trans_le wb)))
    (fun p hp => (H.side p.1 (hp.trans_le wh) p.2).2.1),?_⟩
  intro x y hx hy t e
  have eq := one (kv hx)
  simp only [Q,eq,sub_self,zero_mul,P.zero]
  exact rr x y eq hy t e


open MaximalFlowData VectorFieldData TangentBundleData IntegralCurveData VectorFields

theorem integral (Q : Shift A.E) {I : Set ℝ} (o : IsOpen I)
    (γ : ℝ → core C H.h) (cg : ContinuousOn γ I) (c : ℝ)
    (tm : ∀ t ∈ I, H.h (γ t).val = c+t)
    (along : ∀ t ∈ I, ∀ u ∈ I, Q.q (γ t) (u-t) = γ u) :
    IsIntegralCurveOn (corrected A Q).X I γ := by
  have step (t) (ht : t ∈ I) : (fun u => γ (t+u)) =ᶠ[𝓝 0] Q.q (γ t) := by
    have ht' : ∀ᶠ u in 𝓝 (0:ℝ), t+u ∈ I :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (o.mem_nhds (show t+0 ∈ I by simpa))
    filter_upwards [ht'] with u hu
    simpa using (along t ht _ hu).symm
  apply Q.integral (B := A.B) (D := adjusted A Q) o cg step
  intro t ht g
  have unit : (Q.D A.u).val (γ t) = 1 := by
    change deriv (fun u => A.u.val (Q.q (γ t) u)) 0 = 1
    have eq : (fun u => A.u.val (Q.q (γ t) u)) =ᶠ[𝓝 0] fun u => c + (t+u) := by
      have ht' : ∀ᶠ u in 𝓝 (0:ℝ), t+u ∈ I :=
        (continuous_const.add continuous_id).continuousAt.eventually
          (o.mem_nhds (show t+0 ∈ I by simpa))
      filter_upwards [step t ht,ht'] with u e hu
      rw [← e,A.scalar]
      exact tm _ hu
    exact eq.deriv_eq.trans (((hasDerivAt_id' (0:ℝ)).const_add t).const_add c).deriv
  rw [adjusted_apply,unit,sub_self,zero_mul,add_zero]

structure Travel (H : Height C) where
  m : C.W.X → ℝ → C.W.X
  stay : ∀ x, m x (H.h x) = x
  loc : ∀ x ∈ core C H.h, ∃ ε : Radius, ∀ᶠ y in 𝓝 x, Window C H.h m ε.val y
  side : ∃ w : Radius, ∀ y, y.1.2.val < w.val → ∀ v : unitInterval, m (C.side y) v.val = C.side (y.1,v)

theorem travel {w : Radius} (S : Strips C H.h w) (adapt : A.Adapted w) :
    ∃ D : Travel H, ∀ (I : D13Unified.OpenTimeInterval) (γ : ℝ → core C H.h),
      0 ∈ I.carrier → IsIntegralCurveOn A.X I.carrier γ →
      ∀ t ∈ I.carrier, D.m (γ 0).val (H.h (γ 0).val+t) = (γ t).val := by
  obtain ⟨F,hF⟩ := JointTopology.Flow.flow.1 A.E A.B A.X
  have speed := RegularSlab.speedOfUnit hF A.u A.unit
  rw [A.scalar] at speed
  have tracks : Tracks C H.h w F := by
    intro x t ht y mark
    have e : H.h (F.curve x (t-H.h x.val)).val = t := by rw [rise hF speed _ _ ht]; ring
    have h := coreBounds H.bounds H.bottom H.top (F.curve x (t-H.h x.val))
    rw [e] at h
    obtain ⟨I,γ,h0,hx,hγ,hd,hy⟩ := adapt x t y mark h
    exact (congrArg Subtype.val (((hF x).2.2.2 I γ h0 hx hγ).2 hd)).trans hy
  obtain ⟨m,mv,st,marked⟩ := mergePrescriptions S hF tracks
  refine ⟨⟨m,st,fun x hx => interiorWindow hF (coreOpen H.morse.1) H.morse.1 mv speed
    A.plots ⟨x,hx⟩,w,fun y hy v => marked _ _ _ (.vertical y.1 hy y.2 v)⟩,?_⟩
  intro I γ h0 hγ t ht
  obtain ⟨sub,eq⟩ := (hF (γ 0)).2.2.2 I γ h0 rfl hγ
  have mem := sub ht
  change m _ _ = _
  rw [mv (γ 0) _ (by rw [add_sub_cancel_left]; exact mem),add_sub_cancel_left,eq ht]

def ray (R : ℝ) (u : Rim k q) (v : ℝ) :=
  L.e.symm (recover (dirs u,v-H.h p,R))

variable {R : ℝ}

theorem onRay (u : Rim k q) {v : ℝ} (hR : 0 < R)
    (fit : recover (dirs u,v-H.h p,R) ∈ L.e.target) :
    H.h (ray L R u v) = v := by
  unfold ray
  rw [L.form _ (L.e.map_target fit),L.e.right_inv fit]
  have h : f (recover (dirs u,v-H.h p,R)) = v-H.h p :=
    congrArg (fun w => w.2.1) (Quadratic.coords_recover u (v-H.h p) R hR)
  unfold f at h
  linarith

theorem rimMotion (hR : 0 < R)
    (fit : ∀ u : Rim k q, ∀ v ∈ Icc a b, recover (dirs u,v-H.h p,R) ∈ L.e.target)
    (reg : ∀ u : Rim k q, ∀ v ∈ Icc a b, ray L R u v ∈ core C H.h) :
    ∃ D : Travel H, ∀ u : Rim k q, ∀ v ∈ Ioo a b, ∀ y ∈ Ioo a b,
      D.m (ray L R u v) y = ray L R u y := by
  classical
  let Z := Rim k q × Icc a b
  let j : Z → C.W.X := fun z => ray L R z.1 z.2.val
  have ct : Continuous j := by
    have cd : Continuous (@dirs k q) := by unfold dirs; fun_prop
    have cp : Continuous (fun z : Z => (dirs z.1,z.2.val-H.h p,R)) :=
      (cd.comp continuous_fst).prodMk
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk continuous_const)
    exact L.e.symm.continuousOn.comp_continuous
      ((Quadratic.smooth_recover k q).continuousOn.comp_continuous cp (fun _ => hR))
      (fun z => fit _ _ z.2.property)
  letI := HandleBlock.compactDirections k q
  have sub : range j ⊆ annulus L ∩ core C H.h := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have hv := fit u _ v.property
    refine ⟨⟨L.e.map_target hv,?_⟩,reg _ _ v.property⟩
    change 0 < r (L.e (L.e.symm _))
    rw [L.e.right_inv hv]
    exact hR.trans_eq (congrArg (fun z => z.2.2) (Quadratic.coords_recover u _ R hR)).symm
  obtain ⟨A⟩ := interiorField (C := C) H.morse.1
  obtain ⟨w,Q,S,ad,slideEq⟩ := combine L A (isCompact_range ct) sub
  obtain ⟨D,tr⟩ := travel (corrected A Q) S ad
  refine ⟨D,?_⟩
  intro u v hv y hy
  let I := Ioo (a-v) (b-v)
  have iz : (0:ℝ) ∈ I := ⟨sub_neg.mpr hv.1,sub_pos.mpr hv.2⟩
  have iy : y-v ∈ I := ⟨sub_lt_sub_right hy.1 _,sub_lt_sub_right hy.2 _⟩
  have mem (t) (h : t ∈ I) : v+t ∈ Icc a b := by
    change t ∈ Ioo (a-v) (b-v) at h
    constructor <;> linarith [h.1,h.2]
  let γ : ℝ → core C H.h := fun t => if h : t ∈ I then
    ⟨_,reg u _ (mem t h)⟩ else ⟨_,reg u v (Ioo_subset_Icc_self hv)⟩
  have val (t) (h : t ∈ I) : (γ t).val = ray L R u (v+t) := by simp [γ,h]
  have tm (t) (h : t ∈ I) : H.h (γ t).val = v+t := by
    rw [val _ h]
    exact onRay L u hR (fit _ _ (mem t h))
  have cg : ContinuousOn γ I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g : I → Z := fun t => (u,⟨v+t.val,mem _ t.property⟩)
    have c : Continuous g := continuous_const.prodMk ((continuous_const.add continuous_subtype_val).subtype_mk _)
    exact IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
      ((ct.comp c).congr fun t => (val _ t.property).symm)
  have hγ : IsIntegralCurveOn (corrected A Q).X I γ := by
    apply integral A Q isOpen_Ioo γ cg v tm
    intro t ht l hl
    apply slideEq
    · exact ⟨(u,⟨_,mem _ ht⟩), (val _ ht).symm⟩
    · rw [val _ hl]
      exact L.e.map_target (fit _ _ (mem _ hl))
    · rw [val _ ht,val _ hl,ray,ray,L.e.right_inv (fit _ _ (mem _ ht)),
        L.e.right_inv (fit _ _ (mem _ hl))]
      unfold slide
      change recover ((QuadraticData.coords _).1,(QuadraticData.coords _).2.1 + (l-t),
        (QuadraticData.coords _).2.2) = _
      simp only [Quadratic.coords_recover u _ R hR]
      congr 2
      ring
  let J : D13Unified.OpenTimeInterval := ⟨⟨I,⟨0,iz⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩
  have e := tr J γ iz hγ _ iy
  rw [tm _ iz,val _ iz,val _ iy,add_zero,add_sub_cancel] at e
  exact e


open Physical
theorem scaledRecover {t : ℝ} (ht : 0 < t) (hR : 0 < R) (u : Rim k q) (v : ℝ) :
    t • recover (dirs u,v,R/t^4) = recover (dirs u,t^2*v,R) := by
  let z := recover (dirs u,v,R/t^4)
  have e := Quadratic.coords_recover u v (R/t^4) (by positivity)
  have hr : r z = R/t^4 := congrArg (fun w => w.2.2) e
  have hf : f z = v := congrArg (fun w => w.2.1) e
  have hd : (QuadraticData.coords z).1 = dirs u := congrArg Prod.fst e
  have dir : (QuadraticData.coords (t • z)).1 = dirs u := by
    rw [← hd]
    simp only [QuadraticData.coords,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
  have r' : r (t • z) = R := by rw [rescaleR,hr,div_mul_cancel₀ _ (by positivity)]
  have eq : QuadraticData.coords (t • z) = (dirs u,t^2*v,R) :=
    Prod.ext dir (Prod.ext ((rescaleF _ _).trans (congrArg (t^2 * ·) hf)) r')
  exact (Quadratic.recover_coords _ (r'.symm ▸ hR)).2.2.symm.trans (congrArg recover eq)

theorem rayFit {t : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hf : ∀ z ∈ block k q (R / t^4), t • z ∈ L.e.target)
    (u : Rim k q) (v : ℝ) (hv : v ∈ Icc (H.h p - t^2) (H.h p + t^2)) :
    recover (dirs u,v-H.h p,R) ∈ L.e.target := by
  let l := (v-H.h p)/t^2
  have t2 : 0 < t^2 := by positivity
  have e := scaledRecover ht hR u l
  rw [show t^2*l = v-H.h p from mul_div_cancel₀ _ t2.ne'] at e
  rw [← e]
  apply hf
  have h := Quadratic.coords_recover u l (R/t^4) (by positivity)
  refine ⟨?_,le_of_eq (congrArg (fun w => w.2.2) h)⟩
  rw [show f (recover (dirs u,l,R/t^4)) = l from congrArg (fun w => w.2.1) h]
  exact ⟨(le_div_iff₀ t2).mpr (by linarith [hv.1]),(div_le_iff₀ t2).mpr (by linarith [hv.2])⟩

theorem narrow {t : ℝ} (ht : 0 < t) (hR : 0 < R)
    (ha : 0 < a) (hb : b < 1)
    (lo : a < H.h p - t^2) (hi : H.h p + t^2 < b)
    (hf : ∀ z ∈ block k q (R / t^4), t • z ∈ L.e.target)
    (B : Core H (H.h p - t^2) (H.h p + t^2) k q (R / t^4)) (e : B.inner = scaled L t)
    (D : Travel H)
    (tr : ∀ u : Rim k q, ∀ v ∈ Ioo a b, ∀ y ∈ Ioo a b,
      D.m (ray L R u v) y = ray L R u y)
    (δ : Radius) (big : 2*t^2 < δ.val)
    (win : ∀ x ∈ slab H.h a b, x ∉ tube L R → Window C H.h D.m δ.val x)
    (only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) :
    Nonempty (Piece H (H.h p - t^2) (H.h p + t^2) k q) := by
  have op := interiorEq L ht hf B e
  have pos : 0 < t^2 := by positivity
  have lt : H.h p - t^2 < H.h p + t^2 := by linarith
  have sub : slab H.h (H.h p - t^2) (H.h p + t^2) ⊆ slab H.h a b :=
    preimage_mono (Icc_subset_Icc lo.le hi.le)
  have foot (u : Rim k q) : B.foot (rim u) = ray L R u (H.h p - t^2) := by
    change B.inner (Quadratic.low B.pos (rim u)) = _
    rw [e,scaled,show (Quadratic.low B.pos (rim u)).val = bottom _ (rim u) from rfl,
      Quadratic.rim_bottom B.pos,scaledRecover ht hR,ray]
    rw [show H.h p - t^2 - H.h p = t^2 * (-1) by ring]
  have mot : Nonempty (Core.Motion B) := by
    refine ⟨⟨D.m,δ.val,by linarith,D.stay,?_,?_,D.side⟩⟩
    · intro x hx
      exact win x (sub hx.1) fun h => hx.2 (op ▸ (show x ∈ tube L R ∩
        slab H.h (H.h p - t^2) (H.h p + t^2) from ⟨h,hx.1⟩))
    · intro u v z hz
      rw [foot,tr u _ ⟨lo,lt.trans hi⟩ _ ⟨lo.trans_le v.property.1,v.property.2.trans_lt hi⟩,
        e,scaled,hz,scaledRecover ht hR,ray]
      have eq : t^2*(2*(v.val-(H.h p-t^2))/(H.h p+t^2-(H.h p-t^2))-1) = v.val-H.h p := by
        field_simp [(sub_pos.mpr lt).ne']
        ring
      rw [eq]
  obtain ⟨M⟩ := mot
  have l := (ha.trans lo).le
  have h := (hi.trans hb).le
  exact ⟨B.toPiece (M.cylinder l h lt ⟨_,openTube L R,op⟩) ⟨l,lt,h⟩
    fun x hx y hy cx cy => (only x (sub hx) cx).trans (only y (sub hy) cy).symm⟩


theorem tiny {c a b δ : ℝ} (lo : a < c) (hi : c < b) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ a < c-t^2 ∧ c+t^2 < b ∧ 2*t^2 < δ := by
  have cv : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 ((0:ℝ)^2)) from (show Continuous (fun t : ℝ => t^2) by fun_prop).continuousWithinAt.tendsto)
  filter_upwards [self_mem_nhdsWithin,cv.eventually (gt_mem_nhds (sub_pos.mpr lo)),
    cv.eventually (gt_mem_nhds (sub_pos.mpr hi)),
    cv.eventually (gt_mem_nhds (half_pos hδ))] with t ht h₁ h₂ h₃
  change t^2 < c-a at h₁
  change t^2 < b-c at h₂
  change t^2 < δ/2 at h₃
  exact ⟨ht,by linarith,by linarith,by linarith⟩

/-- Arbitrarily thin symmetric traces in the prescribed height, with exact
framed walls, the product side, and the normalized quadratic seam. -/
theorem smallPiece (hp : IsCritical C.W.smooth H.h p)
    (lo : a < H.h p) (hi : H.h p < b)
    (only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) :
    ∃ k q : ℕ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Nonempty (Piece H (H.h p - t^2) (H.h p + t^2) k q) := by
  obtain ⟨c,g,A,hA,hn⟩ := H.morse.2 p hp
  have idx : HasIndex C.W.smooth H.h p (negativeIndex A) := ⟨c,g,A,hA,rfl⟩
  obtain ⟨j,hd,⟨M⟩⟩ := HandleBlock.model ⟨c,g,A,hA,hn⟩ idx (H.interior p hp)
  obtain ⟨R,hR,hfit⟩ := physicalFit M
  have bottom : 0 < H.h p := by
    refine lt_of_le_of_ne (H.bounds p).1 fun e => H.interior p hp ?_
    rw [← C.ends,← H.bottom]
    exact Or.inl e.symm
  obtain ⟨v,hv,fit⟩ := ((tiny (max_lt lo bottom) (lt_min hi (belowTop H p hp)) one_pos).and hfit).exists
  obtain ⟨vp,left,right,_⟩ := hv
  let i := H.h p-v^2
  let l := H.h p+v^2
  obtain ⟨ia,ip⟩ := max_lt_iff.mp left
  obtain ⟨lb,lp⟩ := lt_min_iff.mp right
  have unique : ∀ x ∈ slab H.h i l, IsCritical C.W.smooth H.h x → x = p :=
    fun x hx => only x (Icc_subset_Icc ia.le lb.le hx)
  have rf := rayFit M vp hR fit
  have reg (u : Rim (negativeIndex A) j) (y) (hy : y ∈ Icc i l) :
      ray M R u y ∈ core C H.h := by
    have eq := onRay M u hR (rf u y hy)
    constructor
    · intro hc
      have e := unique _ (show H.h (ray M R u y) ∈ Icc i l by rw [eq]; exact hy) hc
      have h := congrArg M.e e
      rw [ray,M.e.right_inv (rf u y hy),M.zero] at h
      have er : r (recover (dirs u,y-H.h p,R)) = R :=
        congrArg (fun z => z.2.2) (Quadratic.coords_recover u (y-H.h p) R hR)
      rw [h] at er
      exact hR.ne (by simpa [r] using er)
    · rw [← C.ends,← H.bottom,← H.top]
      exact fun he => he.elim
        (fun e => (ip.trans_le hy.1).ne' (eq.symm.trans e))
        (fun e => (hy.2.trans_lt lp).ne (eq.symm.trans e))
  obtain ⟨D,tr⟩ := rimMotion M hR rf reg
  obtain ⟨w,side⟩ := D.side
  obtain ⟨δ,win⟩ := uniformOutside M side D.loc hR ip lp unique
  have v2 : 0 < v^2 := by positivity
  refine ⟨negativeIndex A,j,?_⟩
  filter_upwards [hfit,tiny (show i < H.h p from sub_lt_self _ v2)
    (show H.h p < l from lt_add_of_pos_right _ v2) δ.property.1] with t hf h
  obtain ⟨ht,lt,gt,big⟩ := h
  obtain ⟨B,e⟩ := scaledCore M hd idx (show 0 < R/t^4 by positivity) ht hf
  exact narrow M ht hR ip lp lt gt hf B e D tr δ big win unique

end Radial

variable {l u : ℝ}

def affine (l u a b x : ℝ) := a + (b-a)*((x-l)/(u-l))

theorem affine_inv (hl : l < u) (ha : a < b) (x : ℝ) :
    affine a b l u (affine l u a b x) = x := by
  unfold affine
  field_simp [(sub_pos.mpr ha).ne',(sub_pos.mpr hl).ne']
  ring

theorem affine_mem (hl : l < u) (ha : a < b) {x : ℝ} (hx : x ∈ Icc l u) :
    affine l u a b x ∈ Icc a b := by
  have n : 0 ≤ (x-l)/(u-l) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hl).le
  have m : (x-l)/(u-l) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hl)).mpr (by linarith [hx.2])
  unfold affine
  constructor <;> nlinarith

def timeChange (hl : l < u) (ha : a < b) : Icc l u ≃ₜ Icc a b where
  toFun x := ⟨_,affine_mem hl ha x.property⟩
  invFun x := ⟨_,affine_mem ha hl x.property⟩
  left_inv x := Subtype.ext (affine_inv hl ha x.val)
  right_inv x := Subtype.ext (affine_inv ha hl x.val)
  continuous_toFun := Continuous.subtype_mk (by unfold affine; fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by unfold affine; fun_prop) _

theorem timePlot (hl : l < u) (ha : a < b) {n : ℕ} {S : Set (ModelData.Euclidean n)}
    (g : S → Icc l u) (x : S) (hg : ambient Subtype.val S g x) :
    ambient Subtype.val S (timeChange hl ha ∘ g) x := by
  apply transfer hg isOpen_univ (mem_univ _)
    (show ContDiffOn ℝ (⊤ : ℕ∞) (affine l u a b) univ by unfold affine; fun_prop)
  exact EventuallyEq.rfl

/-- An expansion of the small slab which is affine in the new height.
The inverse is used to reparametrize the base of the exterior cylinder. -/
structure Stretch (H K : Height C) (l u a b : ℝ) where
  small : l < u
  large : 0 ≤ a ∧ a < b ∧ b ≤ 1
  F : C.W.X → C.W.X
  G : C.W.X → C.W.X
  toBig : MapsTo F (slab H.h l u) (slab K.h a b)
  toSmall : MapsTo G (slab K.h a b) (slab H.h l u)
  fg : RightInvOn G F (slab K.h a b)
  gf : LeftInvOn G F (slab H.h l u)
  cf : ContinuousOn F (slab H.h l u)
  cg : ContinuousOn G (slab K.h a b)
  plot : ∀ {n : ℕ} {S : Set (ModelData.Euclidean n)} (g : S → C.W.X) (x : S),
    (∀ y, g y ∈ slab H.h l u) →
    (charts C.W.smooth S (F ∘ g) x ↔ charts C.W.smooth S g x)
  time : ∀ x ∈ slab H.h l u, K.h (F x) = affine l u a b (H.h x)
  critical : ∀ x ∈ slab H.h l u,
    IsCritical C.W.smooth K.h (F x) ↔ IsCritical C.W.smooth H.h x
  index : ∀ x ∈ slab H.h l u, ∀ k, HasIndex C.W.smooth H.h x k → HasIndex C.W.smooth K.h (F x) k
  side : ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val →
    ∀ i j : unitInterval, i.val ∈ Icc l u → j.val = affine l u a b i.val →
      F (C.side (p,i)) = C.side (p,j)

namespace Stretch
variable (T : Stretch H K l u a b) (P : Piece H l u k q)

def homeo : slab H.h l u ≃ₜ slab K.h a b where
  toFun x := ⟨_,T.toBig x.property⟩
  invFun x := ⟨_,T.toSmall x.property⟩
  left_inv x := Subtype.ext (T.gf x.property)
  right_inv x := Subtype.ext (T.fg x.property)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp T.cf).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp T.cg).subtype_mk _

theorem embed {X : Type*} [TopologicalSpace X] {j : X → C.W.X}
    (hj : IsEmbedding j) (h : ∀ x, j x ∈ slab H.h l u) : IsEmbedding (T.F ∘ j) := by
  let e : X → slab H.h l u := fun x => ⟨_,h x⟩
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp hj
  exact IsEmbedding.subtypeVal.comp (T.homeo.isEmbedding.comp he)

theorem innerMem (z) : P.inner z ∈ slab H.h l u := by
  rw [← P.cover]
  exact Or.inl (mem_range_self z)

theorem outerMem (z) : P.outer z ∈ slab H.h l u := by
  rw [← P.cover]
  exact Or.inr (mem_range_self z)

def expanded : Core K a b k q P.size where
  dim := P.dim
  pos := P.pos
  inner := T.F ∘ P.inner
  emb := T.embed P.emb (innerMem P)
  smooth z n S g x hx := (P.smooth z n S g x hx).trans
    (T.plot (P.inner ∘ g) x (fun y => innerMem P (g y))).symm
  time z := by
    rw [Function.comp_apply,T.time _ (innerMem P z),P.time]
    unfold affine
    field_simp [(sub_pos.mpr T.small).ne']
    <;> ring
  center := by
    obtain ⟨z,hz,hi,_⟩ := P.critical
    exact ⟨z,hz,T.index _ (innerMem P z) _ hi⟩

theorem footEq (w) : (T.expanded P).foot w = T.F (P.foot w) := by
  obtain ⟨z,hz,e⟩ := P.low w
  have eq : Quadratic.low P.pos w = z := Subtype.ext hz.symm
  exact congrArg T.F ((congrArg P.inner eq).trans e)

abbrev Base := level H.h l \ P.foot '' {w | ‖w.2.val‖ < 1}

theorem baseMem (x : ↥(Base P)) : x.val ∈ slab H.h l u := by
  have h : H.h x.val = l := x.property.1
  exact ⟨h.ge,h.le.trans P.interval.2.1.le⟩

theorem bigMem (x : ↥(T.expanded P).base) : x.val ∈ slab K.h a b := by
  have h : K.h x.val = a := x.property.1
  exact ⟨h.ge,h.le.trans T.large.2.1.le⟩

theorem toBase (x : ↥(T.expanded P).base) : T.G x.val ∈ Base P := by
  have e := T.time _ (T.toSmall (T.bigMem P x))
  rw [T.fg (T.bigMem P x),show K.h x.val = a from x.property.1] at e
  constructor
  · change H.h (T.G x.val) = l
    rw [← affine_inv T.small T.large.2.1 (H.h _),← e]
    simp [affine]
  · rintro ⟨w,hw,eq⟩
    exact x.property.2 ⟨w,hw,(T.footEq P w).trans
      ((congrArg T.F eq).trans (T.fg (T.bigMem P x)))⟩

theorem fromBase (x : ↥(Base P)) : T.F x.val ∈ (T.expanded P).base := by
  constructor
  · change K.h _ = a
    rw [T.time _ (baseMem P x),show H.h x.val = l from x.property.1]
    simp [affine]
  · rintro ⟨w,hw,eq⟩
    rw [T.footEq] at eq
    have h : P.foot w ∈ slab H.h l u := by
      obtain ⟨z,_,e⟩ := P.low w
      exact e ▸ innerMem P z
    exact x.property.2 ⟨w,hw,T.gf.injOn h (baseMem P x) eq⟩

def baseMap : ↥(T.expanded P).base ≃ₜ ↥(Base P) where
  toFun x := ⟨_,T.toBase P x⟩
  invFun x := ⟨_,T.fromBase P x⟩
  left_inv x := Subtype.ext (T.fg (T.bigMem P x))
  right_inv x := Subtype.ext (T.gf (baseMem P x))
  continuous_toFun := (T.cg.comp_continuous continuous_subtype_val (T.bigMem P)).subtype_mk _
  continuous_invFun := (T.cf.comp_continuous continuous_subtype_val (baseMem P)).subtype_mk _

def change := (T.baseMap P).prodCongr (timeChange T.large.2.1 T.small)


theorem changePlots {n : ℕ} {S : Set (ModelData.Euclidean n)}
    (g : S → ↥(T.expanded P).base × Icc a b) (x : S) :
    pair (plotsOn C _) (ambient Subtype.val) S g x ↔
    pair (plotsOn C _) (ambient Subtype.val) S (T.change P ∘ g) x := by
  let v := fun y => (T.change P (g y)).1.val
  have eq : T.F ∘ v = fun y => (g y).1.val := funext fun y => T.fg (T.bigMem P (g y).1)
  have e := T.plot v x (fun y => baseMem P (T.change P (g y)).1)
  rw [eq] at e
  exact and_congr e ⟨timePlot T.large.2.1 T.small (Prod.snd ∘ g) x,fun h => by
    have H' := timePlot T.small T.large.2.1 (Prod.snd ∘ T.change P ∘ g) x h
    rwa [show timeChange T.small T.large.2.1 ∘ Prod.snd ∘ T.change P ∘ g = Prod.snd ∘ g
      from funext fun y => Subtype.ext (affine_inv T.large.2.1 T.small _)] at H'⟩

def move := T.F ∘ P.outer ∘ T.change P

theorem moveTime (z) : K.h (T.move P z) = z.2.val := by
  unfold move
  rw [Function.comp_apply,Function.comp_apply,T.time _ (outerMem P _),P.height]
  exact affine_inv T.large.2.1 T.small _

theorem moveStart (z) (h : z.2.val = a) : T.move P z = z.1.val := by
  have eq : (T.change P z).2.val = l := by
    change affine a b l u z.2.val = l
    simp [affine,h]
  unfold move
  rw [Function.comp_apply,Function.comp_apply,P.start _ eq]
  exact T.fg (T.bigMem P z.1)

theorem moveMeet (z : block k q P.size) (w : ↥(T.expanded P).base × Icc a b) :
    (T.expanded P).inner z = T.move P w ↔ ∃ v : Rim k q,
      z.val = recover (dirs v,2*(w.2.val-a)/(b-a)-1,P.size) ∧
      w.1.val = (T.expanded P).foot (rim v) := by
  have coord : 2*((T.change P w).2.val-l)/(u-l)-1 = 2*(w.2.val-a)/(b-a)-1 := by
    change 2*(affine a b l u w.2.val-l)/(u-l)-1 = _
    unfold affine
    field_simp [(sub_pos.mpr T.small).ne',(sub_pos.mpr T.large.2.1).ne']
    <;> ring
  change T.F (P.inner z) = T.F (P.outer (T.change P w)) ↔ _
  rw [show T.F (P.inner z) = T.F (P.outer (T.change P w)) ↔ P.inner z = P.outer (T.change P w)
    from ⟨T.gf.injOn (innerMem P z) (outerMem P _),congrArg _⟩,P.meet,coord]
  apply exists_congr
  intro v
  rw [T.footEq]
  refine and_congr_right fun _ => ⟨fun e => (T.fg (T.bigMem P w.1)).symm.trans (congrArg T.F e),?_⟩
  intro e
  obtain ⟨z',_,ez⟩ := P.low (rim v)
  change T.G w.1.val = _
  rw [e,← ez,T.gf (innerMem P z')]

theorem moveCover :
    range (T.expanded P).inner ∪ range (T.move P) = slab K.h a b := by
  change range (T.F ∘ P.inner) ∪ range (T.F ∘ P.outer ∘ T.change P) = _
  rw [range_comp,range_comp,(T.change P).surjective.range_comp,← image_union,P.cover]
  exact subset_antisymm (image_subset_iff.mpr T.toBig) fun x hx =>
    ⟨_,T.toSmall hx,T.fg hx⟩

theorem moveSide :
    ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
      ∀ z : ↥(T.expanded P).base × Icc a b, ∀ t : unitInterval, z.1.val = C.side (p,t) →
        ∀ v : unitInterval, z.2.val = v.val → T.move P z = C.side (p,v) := by
  obtain ⟨r,hr⟩ := P.fixed
  obtain ⟨s,hs⟩ := T.side
  refine ⟨min (min r s) (min H.width K.width),?_⟩
  intro p hp z t e v ev
  change p.2.val < min (min r.val s.val) (min H.width.val K.width.val) at hp
  simp only [lt_min_iff] at hp
  have eq : t.val = a := ((K.side _ hp.2.2 t).1).symm.trans
    ((congrArg K.h e.symm).trans z.1.property.1)
  let i : unitInterval := ⟨l,P.interval.1,P.interval.2.1.le.trans P.interval.2.2⟩
  have il : i.val ∈ Icc l u := ⟨le_rfl,T.small.le⟩
  have src : C.side (p,i) ∈ slab H.h l u := by
    change H.h (C.side (p,i)) ∈ Icc l u
    rw [(H.side _ hp.2.1 i).1]
    exact il
  have fe : T.F (C.side (p,i)) = C.side (p,t) :=
    hs p hp.1.2 i t il (by change t.val = affine l u a b l; simp [affine,eq])
  have base : (T.change P z).1.val = C.side (p,i) := by
    change T.G z.1.val = _
    rw [e,← fe,T.gf src]
  let y := (T.change P z).2
  let j : unitInterval := ⟨y.val,P.interval.1.trans y.property.1,y.property.2.trans P.interval.2.2⟩
  obtain ⟨_,w,hw,hw'⟩ := hr p hp.1.1 j y.property
  have we : w = T.change P z := by
    apply Prod.ext
    · exact Subtype.ext ((hw' i rfl).trans base.symm)
    · exact Subtype.ext ((P.height w).symm.trans ((congrArg H.h hw).trans (H.side _ hp.2.1 j).1))
  have et : v.val = affine l u a b j.val := ev.symm.trans
    (affine_inv T.large.2.1 T.small z.2.val).symm
  change T.F (P.outer (T.change P z)) = _
  rw [← we,hw]
  exact hs _ hp.1.2 j v y.property et

def cylinder : Cylinder (T.expanded P) where
  move := T.move P
  smooth := by
    refine ⟨T.embed (P.exterior.1.comp (T.change P).isEmbedding)
      (fun z => outerMem P _),?_⟩
    intro z n S g x hx
    exact (T.changePlots P g x).trans ((P.exterior.2 _ n S (T.change P ∘ g) x rfl).trans
      (T.plot (P.outer ∘ T.change P ∘ g) x (fun y => outerMem P _)).symm)
  start := T.moveStart P
  time := T.moveTime P
  cover := T.moveCover P
  meet := T.moveMeet P
  side := T.moveSide P

def piece : Piece K a b k q := by
  apply (T.expanded P).toPiece (T.cylinder P) T.large
  intro x hx y hy cx cy
  obtain ⟨z,_,_,only⟩ := P.critical
  have uniq (w) (hw : w ∈ slab K.h a b) (hc : IsCritical C.W.smooth K.h w) :
      w = T.F (P.inner z) := by
    have h := (T.critical _ (T.toSmall hw)).mp ((T.fg hw).symm ▸ hc)
    exact (T.fg hw).symm.trans (congrArg T.F ((only _ (T.toSmall hw)).mp h))
  exact (uniq x hx cx).trans (uniq y hy cy).symm

end Stretch

theorem elementaryOfStretch
    (expand : ∀ (H : Height C) (a b : ℝ) (p : C.W.X), 0 ≤ a → b ≤ 1 →
      a < H.h p → H.h p < b → IsCritical C.W.smooth H.h p →
      (∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ K : Height C, Earlier H K a ∧ above K b = above H b ∧
        Nonempty (Stretch H K (H.h p - t^2) (H.h p + t^2) a b)) :
    Elementary C := by
  intro H a b p ha hb lo hi hp only
  obtain ⟨k,q,h⟩ := Radial.smallPiece hp lo hi only
  obtain ⟨t,⟨P⟩,K,e,f,⟨T⟩⟩ := (h.and (expand H a b p ha hb lo hi hp only)).exists
  exact ⟨K,k,q,e,f,⟨T.piece P⟩⟩


namespace Reheight
open scoped ContDiff
open Bands.Fitting
open private Rising Rising.congr bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

/-- Positive interpolation in height, affine on a neighborhood of the
critical value and the identity on neighborhoods of both cuts. -/
theorem profile (al : a < l) (lc : l < c) (cu : c < u) (ub : u < b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      (∀ x, x ≤ a ∨ b ≤ x → g =ᶠ[𝓝 x] id) ∧ g =ᶠ[𝓝 c] affine l u a b := by
  let f := affine l u a b
  have ab := al.trans (lc.trans (cu.trans ub))
  have lu := lc.trans cu
  have rise (x) : Rising f x := by
    have hd : HasDerivAt f ((b-a)*(1/(u-l))) x :=
      ((((hasDerivAt_id' x).sub_const l).div_const (u-l)).const_mul (b-a)).const_add a
    exact ⟨(show ContDiff ℝ ∞ f by unfold f affine; fun_prop).contDiffAt,
      hd.deriv.symm ▸ mul_pos (sub_pos.mpr ab) (one_div_pos.mpr (sub_pos.mpr lu))⟩
  have ident (x : ℝ) : Rising id x := ⟨contDiffAt_id,by simp⟩
  have mono := strictMono_of_deriv_pos (f := f) (fun x => (rise x).2)
  have ea : f l = a := by simp [f,affine]
  have eb : f u = b := by simp [f,affine,(sub_pos.mpr lu).ne']
  obtain ⟨h,L,R,D⟩ := bridge (f := id) (g := f) (al.trans lc)
    (ea ▸ mono lc : a < f c) (Eventually.of_forall ident) (Eventually.of_forall rise)
  have dh (x) : Rising h x := by
    rcases le_total x a with e|e
    · exact Rising.congr (ident x) (L x e)
    rcases le_total x c with i|i
    · exact D x ⟨e,i⟩
    exact Rising.congr (rise x) (R x i)
  have hc : h c < b := (R c le_rfl).eq_of_nhds.trans_lt ((mono cu).trans_eq eb)
  obtain ⟨g,L',R',D'⟩ := bridge (g := id) (cu.trans ub) hc
    (Eventually.of_forall dh) (Eventually.of_forall ident)
  have dg (x) : Rising g x := by
    rcases le_total x c with e|e
    · exact Rising.congr (dh x) (L' x e)
    rcases le_total x b with i|i
    · exact D' x ⟨e,i⟩
    exact Rising.congr (ident x) (R' x i)
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x => (dg x).1),fun x => (dg x).2,?_,
    (L' c le_rfl).trans (R c le_rfl)⟩
  intro x hx
  exact hx.elim (fun h => (L' x (h.trans (al.trans lc).le)).trans (L x h)) (R' x)

structure Clock (a l c u b : ℝ) where
  F : ℝ × ℝ → ℝ
  vert : Vertical 2 F
  fixed : ∀ x, x ≤ a ∨ b ≤ x → ∀ᶠ y in 𝓝 x, ∀ v, F (v,y) = y
  middle : (fun x => F (0,x)) =ᶠ[𝓝 c] affine l u a b

theorem clock (ha : 0 ≤ a) (al : a < l) (lc : l < c) (cu : c < u) (ub : u < b)
    (hb : b ≤ 1) : Nonempty (Clock a l c u b) := by
  obtain ⟨g,cg,dg,off,mid⟩ := profile al lc cu ub
  let w : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let F : ℝ × ℝ → ℝ := fun p => p.2 + w p.1 * (g p.2 - p.2)
  have fixed (x) (h : x ≤ a ∨ b ≤ x) : ∀ᶠ y in 𝓝 x, ∀ v, F (v,y) = y := by
    filter_upwards [off x h] with y e v
    simp [F,e]
  refine ⟨⟨F,⟨?_,?_,?_⟩,fixed,?_⟩⟩
  · exact contDiff_snd.add ((w.contDiff.comp contDiff_fst).mul
      ((cg.comp contDiff_snd).sub contDiff_snd))
  · intro x y
    have dy := (cg.differentiable (by simp) y).hasDerivAt
    have d : HasDerivAt (fun t => F (x,t)) (1+w x*(deriv g y-1)) y :=
      (hasDerivAt_id' y).add ((dy.sub (hasDerivAt_id' y)).const_mul (w x))
    rw [d.deriv]
    have h : 0 ≤ w x := w.nonneg
    have i : w x ≤ 1 := w.le_one
    rcases h.eq_or_lt with e|e
    · rw [← e]; norm_num
    nlinarith [mul_pos e (dg y)]
  · intro x y h
    rcases h with h|h
    · have e : w x = 0 := w.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact (by norm_num : (1:ℝ) ≤ 2).trans h)
      simp [F,e]
    exact (fixed y (by rcases le_abs.mp h with h|h <;> [right;left] <;> linarith)).self_of_nhds x
  · have z : w 0 = 1 := w.eventuallyEq_one.eq_of_nhds
    filter_upwards [mid] with x e
    simp [F,z,e]


open private JointTopology.TraceMorse.descend from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin

theorem away (C : Region.{u} d) (w : Radius) (x : C.W.X) (hx : x ∉ range C.side) :
    ∀ᶠ y in 𝓝 x, y ∉ C.side '' {p | p.1.2.val < w.val} := by
  letI := C.W.smooth.topologicalManifold.hausdorff
  letI := TopologicalManifold.locallyCompactSpace C.W.smooth.topologicalManifold
  letI := C.S.closed.1
  obtain ⟨K,ck,mk⟩ := exists_compact_mem_nhds x
  obtain ⟨i,hi⟩ := C.escape K ck
  let j : (C.S.X × Icc i.val w.val) × unitInterval → C.W.X := fun p =>
    C.side ((p.1.1,⟨p.1.2.val,i.property.1.trans_le p.1.2.property.1,
      p.1.2.property.2.trans_lt w.property.2⟩),p.2)
  have cj : Continuous j := by
    unfold j
    apply C.chart.1.continuous.comp
    fun_prop
  have ne : x ∉ range j := by rintro ⟨z,rfl⟩; exact hx ⟨_,rfl⟩
  filter_upwards [mk,(isCompact_range cj).isClosed.isOpen_compl.mem_nhds ne] with y hy hn
  rintro ⟨⟨⟨z,r⟩,t⟩,h,rfl⟩
  have hr : i.val ≤ r.val := le_of_not_gt fun lt => hi ((z,r),t) lt hy
  exact hn ⟨((z,⟨r.val,hr,le_of_lt h⟩),t),rfl⟩

structure Depth (H : Height C) where
  v : C.W.X → ℝ
  sm : IsSmoothReal C.W.smooth v
  along : ∀ (p : C.S.X × Radius) (t u : unitInterval), v (C.side (p,t)) = v (C.side (p,u))
  near : ∃ w : Radius, w ≤ H.width ∧ ∀ p, p.1.2.val < w.val → v (C.side p) = 2
  localize : ∀ x, (∀ᶠ y in 𝓝 x, v y = 0) ∨ ∃ p, p.1.2.val < H.width.val ∧ C.side p = x

theorem depth (H : Height C) : Nonempty (Depth H) := by
  obtain ⟨r,hr,hr'⟩ := exists_between H.width.property.1
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  let g : ℝ → ℝ := fun t => 2*Real.smoothTransition ((r-t)/(r-s))
  have sg : ContDiff ℝ ∞ g := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _))
  let v : C.W.X → ℝ := Function.extend C.side (fun p => g p.1.2.val) (fun _ => 0)
  have val (p) : v (C.side p) = g p.1.2.val := C.chart.1.injective.extend_apply _ _ _
  have zero (y) (hy : y ∉ C.side '' {p | p.1.2.val < r}) : v y = 0 := by
    by_cases h : y ∈ range C.side
    · obtain ⟨p,rfl⟩ := h
      have he : r ≤ p.1.2.val := le_of_not_gt fun hp => hy ⟨p,hp,rfl⟩
      rw [val]
      unfold g
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_pos.mpr hs').le),mul_zero]
    exact Function.extend_apply' _ _ _ h
  have away' (x) (h : x ∉ range C.side) : ∀ᶠ y in 𝓝 x, v y = 0 :=
    (away C ⟨r,hr,hr'.trans H.width.property.2⟩ x h).mono zero
  refine ⟨⟨v,?_,fun p t u => (val (p,t)).trans (val (p,u)).symm,
    ⟨⟨s,hs,hs'.trans (hr'.trans H.width.property.2)⟩,(hs'.trans hr').le,?_⟩,?_⟩⟩
  · intro x
    by_cases h : x ∈ range C.side
    · obtain ⟨p,rfl⟩ := h
      apply JointTopology.TraceMorse.descend C.chart
      intro n S f z _ hf
      exact transfer hf.1.2 isOpen_univ (mem_univ _) sg.contDiffOn
        (Eventually.of_forall fun y => (val (f y)).symm)
    exact ScalarContDiffAt.congr (ScalarContDiffAt.const _ _ 0 _) (show v =ᶠ[𝓝 x] (fun _ => 0) from away' _ h).symm
  · intro p hp
    rw [val]
    unfold g
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hs')).mpr
      (by change p.1.2.val < s at hp; linarith)),mul_one]
  · intro x
    by_cases h : x ∈ range C.side
    · obtain ⟨p,rfl⟩ := h
      by_cases i : p.1.2.val < H.width.val
      · exact .inr ⟨p,i,rfl⟩
      left
      have op := C.chart.1.isOpenMap _ (isOpen_lt (continuous_const (y := r))
        (show Continuous (fun z : (C.S.X × Radius) × unitInterval => z.1.2.val) by fun_prop)
        )
      filter_upwards [op.mem_nhds ⟨p,hr'.trans_le (le_of_not_gt i),rfl⟩] with y hy
      obtain ⟨q,hq,rfl⟩ := hy
      apply zero
      rintro ⟨z,hz,e⟩
      obtain rfl := C.chart.1.injective e
      exact (show r < z.1.2.val from hq).not_gt hz
    exact .inl (away' _ h)


theorem critCongr {f g : C.W.X → ℝ} {x} (e : f =ᶠ[𝓝 x] g) :
    IsCritical C.W.smooth f x → IsCritical C.W.smooth g x := by
  rintro ⟨i,F,⟨ci,mi,U,o,u,s,h⟩,d⟩
  exact ⟨i,F,⟨ci,mi,U,o,u,s,h.trans e⟩,d⟩

theorem hessCongr {f g : C.W.X → ℝ} {x i F A} (e : f =ᶠ[𝓝 x] g) :
    HasHessianIn C.W.smooth f x i F A → HasHessianIn C.W.smooth g x i F A := by
  rintro ⟨⟨⟨ci,mi,U,o,u,s,h⟩,d⟩,a⟩
  exact ⟨⟨⟨ci,mi,U,o,u,s,h.trans e⟩,d⟩,a⟩

theorem idxCongr {f g : C.W.X → ℝ} {x} (e : f =ᶠ[𝓝 x] g) :
    HasIndex C.W.smooth f x k → HasIndex C.W.smooth g x k := by
  rintro ⟨i,F,A,h,l⟩
  exact ⟨i,F,A,hessCongr e h,l⟩

theorem composeCrit {f g : C.W.X → ℝ} {x} {v : ℝ → ℝ} (sv : ContDiff ℝ ∞ v)
    (e : v ∘ f =ᶠ[𝓝 x] g) (h : IsCritical C.W.smooth f x) :
    IsCritical C.W.smooth g x := by
  obtain ⟨i,F,⟨ci,mi,U,o,u,s,eq⟩,d⟩ := h
  refine ⟨i,v ∘ F,⟨ci,mi,U,o,u,sv.comp_contDiffOn s,(eq.fun_comp v).trans e⟩,?_⟩
  rw [fderiv_comp _ (sv.differentiable (by simp) _)
    ((s.contDiffAt (o.mem_nhds u)).differentiableAt (by simp)),d]
  simp

namespace Clock
variable (J : Clock a l c u b) (V : Depth H)

def h (x : C.W.X) := J.F (V.v x,H.h x)

theorem sm : IsSmoothReal C.W.smooth (J.h V) := by
  intro x
  have prod : openProduct (charts C.W.smooth) (charts C.W.smooth) id :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  apply JointTopology.TraceMorse.descend prod (x := x)
  intro n S g y _ hg
  have hv := RegularSlab.scalarPlot V.sm hg
  have hh := RegularSlab.scalarPlot H.morse.1 hg
  have hp : ambient (fun z => (V.v z,H.h z)) S g y :=
    (Quadratic.ambientPair g).mpr ⟨hv,hh⟩
  exact transfer hp isOpen_univ (mem_univ _) J.vert.smooth.contDiffOn .rfl

theorem germ {x} (hx : H.h x ≤ a ∨ b ≤ H.h x) : J.h V =ᶠ[𝓝 x] H.h :=
  ((RegularSlab.scalarContinuous H.morse.1).continuousAt.eventually (J.fixed _ hx)).mono
    fun y hy => hy (V.v y)

theorem onSide (p : C.S.X × Radius) (hp : p.2.val < H.width.val) (t : unitInterval) :
    J.h V (C.side (p,t)) = J.F (V.v (C.side (p,0)),t.val) := by
  rw [h,V.along p t 0,(H.side p hp t).1]

theorem regularSide (p : C.S.X × Radius) (hp : p.2.val < H.width.val) (t : unitInterval)
    (ht : t.val ∈ Ioo (0:ℝ) 1) : ¬ IsCritical C.W.smooth (J.h V) (C.side (p,t)) := by
  rintro ⟨i,F,⟨hi,mi,U,o,u,s,eq⟩,d⟩
  let L : ℝ → ModelData.Euclidean 1 := fun y _ => y
  let D := {z : ModelData.Euclidean 1 | z 0 ∈ Icc (0:ℝ) 1}
  let z : D := ⟨L t.val,t.property⟩
  let g : D → (C.S.X × Radius) × unitInterval := fun y => (p,⟨y.val 0,y.property⟩)
  have test : charts C.W.smooth D (C.side ∘ g) z := by
    apply (C.chart.2 _ _ _ g z rfl).mp
    refine ⟨⟨⟨continuousAt_const,?_⟩,univ,isOpen_univ,mem_univ _,fun _ => p.2.val,
      contDiffOn_const,.rfl⟩,univ,isOpen_univ,mem_univ _,fun y => y 0,
      (contDiff_apply ℝ _ (0 : Fin 1)).contDiffOn,.rfl⟩
    intro j _ _
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (j p.1).val,contDiffOn_const,.rfl⟩
  obtain ⟨W,ow,m,G,sg,eg⟩ := test.2 i hi mi
  have eg' : (G ∘ L) t.val = (i (C.side (p,t))).val := eg.eq_of_nhds
  have df := (s.contDiffAt (o.mem_nhds u)).differentiableAt (by simp)
  rw [← eg'] at df d
  have dl : DifferentiableAt ℝ L t.val := by unfold L; fun_prop
  have dg := ((sg.contDiffAt (ow.mem_nhds m)).differentiableAt (by simp)).comp t.val dl
  have der := df.hasFDerivAt.comp_hasDerivAt t.val dg.hasDerivAt
  rw [d,zero_apply] at der
  have ev : (F ∘ G ∘ L) =ᶠ[𝓝 t.val] fun y => J.F (V.v (C.side (p,0)),y) := by
    have e : ∀ᶠ y in 𝓝 z, F (G y.val) = J.F (V.v (C.side (p,0)),y.val 0) := by
      filter_upwards [eg,test.1.eventually eq] with y h k
      exact (congrArg F h).trans (k.trans (J.onSide V p hp (g y).2))
    rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
    rw [← map_nhds_subtype_val t]
    let j : unitInterval → D := fun v => ⟨L v.val,v.property⟩
    have cj : Continuous j := by unfold j L; fun_prop
    exact (cj.continuousAt (x := t)).eventually e
  exact (J.vert.pos _ _).ne' (der.congr_of_eventuallyEq ev.symm).deriv

theorem oldCrit (ha : 0 ≤ a) (hb : b ≤ 1) {x} (hc : IsCritical C.W.smooth (J.h V) x) :
    IsCritical C.W.smooth H.h x := by
  by_cases e : H.h x ≤ a ∨ b ≤ H.h x
  · exact critCongr (J.germ V e) hc
  push Not at e
  rcases V.localize x with hz|⟨p,hp,rfl⟩
  · apply composeCrit (v := fun y => J.vert.back (0,y))
      (J.vert.back_smooth.comp (contDiff_const.prodMk contDiff_id)) _ hc
    filter_upwards [hz] with y hy
    simp only [Function.comp_apply,h,hy]
    exact (J.vert.slice 0).symm_apply_apply _
  · rw [(H.side p.1 hp p.2).1] at e
    exact False.elim (J.regularSide V _ hp p.2 ⟨ha.trans_lt e.1,e.2.trans_le hb⟩ hc)


theorem strict (x : ℝ) : StrictMono (fun y => J.F (x,y)) :=
  strictMono_of_deriv_pos (J.vert.pos x)

theorem left (x : ℝ) : J.F (x,a) = a := (J.fixed _ (.inl le_rfl)).self_of_nhds x
theorem right (x : ℝ) : J.F (x,b) = b := (J.fixed _ (.inr le_rfl)).self_of_nhds x

theorem outside {x} (hx : H.h x ≤ a ∨ b ≤ H.h x) : J.h V x = H.h x :=
  (J.germ V hx).eq_of_nhds

theorem levels {y : ℝ} (hy : y ≤ a ∨ b ≤ y) :
    level (J.h V) y = level H.h y := by
  ext x
  change J.F (V.v x,H.h x) = y ↔ H.h x = y
  exact ⟨fun e => (J.strict _).injective (e.trans ((J.fixed _ hy).self_of_nhds _).symm),
    fun e => by rw [e]; exact (J.fixed _ hy).self_of_nhds _⟩

theorem slabEq : slab (J.h V) a b = slab H.h a b := by
  ext x
  change J.F (V.v x,H.h x) ∈ Icc a b ↔ H.h x ∈ Icc a b
  have h := (J.strict (V.v x)).le_iff_le (a := a) (b := H.h x)
  have i := (J.strict (V.v x)).le_iff_le (a := H.h x) (b := b)
  rw [J.left] at h
  rw [J.right] at i
  exact and_congr h i

end Clock

structure Data (H : Height C) (p : C.W.X) (a l u b : ℝ) where
  ha : 0 ≤ a
  hb : b ≤ 1
  al : a < l
  lc : l < H.h p
  cu : H.h p < u
  ub : u < b
  hp : IsCritical C.W.smooth H.h p
  only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p
  J : Clock a l (H.h p) u b
  V : Depth H

namespace Data
variable (D : Data H p a l u b)

def h := D.J.h D.V

theorem localForm {x} (hc : IsCritical C.W.smooth H.h x) :
    ∃ m : ℝ, 0 < m ∧ ∃ n : ℝ, D.h =ᶠ[𝓝 x] TraceMorse.rescale m n H.h := by
  by_cases o : H.h x ≤ a ∨ b ≤ H.h x
  · refine ⟨1,one_pos,0,?_⟩
    filter_upwards [D.J.germ D.V o] with y hy
    change D.J.h D.V y = 1*H.h y + 0
    rw [hy,one_mul,add_zero]
  push Not at o
  have e := D.only x ⟨o.1.le,o.2.le⟩ hc
  subst x
  have hz : ∀ᶠ y in 𝓝 p, D.V.v y = 0 := by
    rcases D.V.localize p with z|⟨w,hw,eq⟩
    · exact z
    exact False.elim ((H.side _ hw w.2).2.1 (eq.symm ▸ hc))
  let m := (b-a)/(u-l)
  refine ⟨m,div_pos (sub_pos.mpr (o.1.trans o.2)) (sub_pos.mpr (D.lc.trans D.cu)),a-m*l,?_⟩
  filter_upwards [hz,(RegularSlab.scalarContinuous H.morse.1).continuousAt.eventually
    D.J.middle] with y hy ey
  change D.J.F (D.V.v y,H.h y) = m*H.h y + (a-m*l)
  change D.J.F (0,H.h y) = _ at ey
  rw [hy,ey]
  unfold m affine
  ring

theorem crit (x) : IsCritical C.W.smooth D.h x ↔ IsCritical C.W.smooth H.h x := by
  refine ⟨D.J.oldCrit D.V D.ha D.hb,fun hc => ?_⟩
  obtain ⟨m,_,n,e⟩ := D.localForm hc
  exact critCongr e.symm (TraceMorse.critical_rescale m n hc)

theorem morse : IsMorse C.W.smooth D.h := by
  refine ⟨D.J.sm D.V,fun x hx => ?_⟩
  have hc := (D.crit x).mp hx
  obtain ⟨m,hm,n,e⟩ := D.localForm hc
  obtain ⟨i,F,A,hA,ns⟩ := (TraceMorse.morse_rescale hm n H.morse).2 x
    (TraceMorse.critical_rescale m n hc)
  exact ⟨i,F,A,hessCongr e.symm hA,ns⟩

theorem index {x} (hi : HasIndex C.W.smooth H.h x k) : HasIndex C.W.smooth D.h x k := by
  have hc : IsCritical C.W.smooth H.h x := by
    obtain ⟨i,F,_,hh,_⟩ := hi
    exact ⟨i,F,hh.1⟩
  obtain ⟨m,hm,n,e⟩ := D.localForm hc
  exact idxCongr e.symm (TraceMorse.index_rescale hm n hi)

theorem inj : InjOn D.h {x | IsCritical C.W.smooth D.h x} := by
  intro x hx y hy e
  have h₁ := (D.crit x).mp hx
  have h₂ := (D.crit y).mp hy
  by_cases h : x ∈ slab H.h a b
  · have g : D.h x ∈ Icc a b := show x ∈ slab D.h a b from (D.J.slabEq D.V).symm ▸ h
    rw [e] at g
    have h' : y ∈ slab H.h a b := (D.J.slabEq D.V) ▸ (show y ∈ slab D.h a b from g)
    exact (D.only _ h h₁).trans (D.only _ h' h₂).symm
  have g : H.h x ≤ a ∨ b ≤ H.h x := by
    by_contra! hn
    exact h ⟨hn.1.le,hn.2.le⟩
  have k : y ∈ level D.h (H.h x) := e.symm.trans (D.J.outside D.V g)
  rw [show level D.h (H.h x) = _ from D.J.levels D.V g] at k
  exact H.distinct h₁ h₂ (Eq.symm k)

theorem height : ∃ K : Height C, K.h = D.h := by
  have hc : {x | IsCritical C.W.smooth D.h x}.Finite :=
    H.finite.subset (fun x hx => (D.crit x).mp hx)
  have low : ∀ᶠ y in 𝓝 (0:ℝ), ∀ v, D.J.F (v,y) = y := D.J.fixed _ (.inl D.ha)
  have high : ∀ᶠ y in 𝓝 (0:ℝ), ∀ v, D.J.F (v,1-y) = 1-y :=
    (continuous_const.sub continuous_id).continuousAt.eventually
      (D.J.fixed (1-0) (.inr (by simpa using D.hb)))
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (low.and high)
  obtain ⟨w,wh,hw⟩ := D.V.near
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd w.property.1)
  obtain ⟨rd,rw⟩ := lt_min_iff.mp hr'
  have rs := rw.trans_le (show w.val ≤ H.width.val from wh)
  have sub (z : ℝ) (hz : 0 ≤ z) (lt : z < r) : z ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz]
    exact lt.trans rd
  apply regularFlow C D.h ⟨r,hr,rs.trans H.width.property.2⟩ D.morse hc
    (fun x hx => H.interior _ ((D.crit x).mp hx)) D.inj _
    ((D.J.levels D.V (.inl D.ha)).trans H.bottom) ((D.J.levels D.V (.inr D.hb)).trans H.top)
  · intro z hz
    have e := ((H.ends ⟨_,z.2.property.1,(lt_trans hz (rs.trans H.width.property.2)).le⟩
      (lt_trans hz rs)).1 z.1 z.2 rfl).1
    change D.J.F (_,H.h (C.left.j z)) = _
    rw [e]
    exact (hδ (sub _ z.2.property.1 hz)).1 _
  · intro z hz
    have e := ((H.ends ⟨_,z.2.property.1,(lt_trans hz (rs.trans H.width.property.2)).le⟩
      (lt_trans hz rs)).2 z.1 z.2 rfl).1
    change D.J.F (_,H.h (C.right.j z)) = _
    rw [e]
    exact (hδ (sub _ z.2.property.1 hz)).2 _
  · intro z hz
    obtain ⟨e,n,_⟩ := H.side z.1 (lt_trans hz rs) z.2
    refine ⟨?_,fun h => n ((D.crit _).mp h)⟩
    change D.J.F (D.V.v (C.side z),H.h (C.side z)) = _
    rw [e,hw _ (lt_trans hz rw)]
    exact D.J.vert.fixed _ _ (.inl (le_abs_self _))
  · intro x
    have m := (D.J.strict (D.V.v x)).monotone
    exact ⟨le_trans ((low.self_of_nhds _).symm.le) (m (H.bounds x).1),
      (m (H.bounds x).2).trans ((D.J.fixed 1 (.inr D.hb)).self_of_nhds _).le⟩


theorem ab (D : Data H p a l u b) : a < b := D.al.trans (D.lc.trans (D.cu.trans D.ub))
theorem lu (D : Data H p a l u b) : l < u := D.lc.trans D.cu

theorem earlier (K : Height C) (e : K.h = D.h) : Earlier H K a where
  levels y hy := by rw [e]; exact D.J.levels D.V (.inl hy)
  crit x := by rw [e]; exact D.crit x
  index _ _ _ h := by rw [e]; exact D.index h

theorem future (K : Height C) (e : K.h = D.h) : above K b = above H b := by
  ext x
  change IsCritical _ K.h x ∧ b < K.h x ↔ IsCritical _ H.h x ∧ b < H.h x
  rw [e,D.crit]
  have h := (D.J.strict (D.V.v x)).lt_iff_lt (a := b) (b := H.h x)
  rw [D.J.right] at h
  exact and_congr_right fun _ => h

end Data

structure Band (H : Height C) (i j : ℝ) : Prop where
  lo : 0 ≤ i
  hi : j ≤ 1
  reg : regular C H.h i j

namespace Band
variable {i j : ℝ} (B : Band H i j)
include B

theorem smooth {n : ℕ} {S : Set (ModelData.Euclidean n)} (g : S → C.W.X) (t : S → ℝ) (x : S)
    (hg : charts C.W.smooth S g x) (ht : ambient id S t x)
    (ok : ∀ᶠ y in 𝓝 x, g y ∈ slab H.h i j ∧ t y ∈ Icc i j) :
    charts C.W.smooth S (fun y => H.flow.move (g y) (t y)) x := by
  classical
  obtain ⟨travel,test⟩ := H.flow.travel _ _ B.lo B.hi B.reg
  let a := H.h (g x)
  have ha : a ∈ Icc i j := ok.self_of_nhds.1
  let m := fun p : level H.h a × Icc i j => H.flow.move p.1.val p.2.val
  obtain ⟨emb,cov,plot⟩ := test a ha
  letI : Nonempty (level H.h a × Icc i j) := ⟨⟨g x,rfl⟩,⟨_,ha⟩⟩
  let h := Function.invFun m ∘ g
  have eq : m ∘ h =ᶠ[𝓝 x] g := by
    filter_upwards [ok] with y hy
    exact Function.invFun_eq (show g y ∈ range m by rw [show range m = _ from cov]; exact hy.1)
  let v := fun y => if e : t y ∈ Icc i j then (⟨_,e⟩ : Icc i j) else ⟨_,ha⟩
  have ev : ∀ᶠ y in 𝓝 x, (v y).val = t y := ok.mono fun y h => by simp only [v,dite_eq_left h.2]
  have ph := (plot _ n S h x rfl).mpr (plot_congr (C := C) hg eq.symm)
  have pv : ambient Subtype.val S v x := by
    obtain ⟨U,o,u,G,s,e⟩ := ht
    exact ⟨U,o,u,G,s,e.trans (show t =ᶠ[𝓝 x] Subtype.val ∘ v from ev.mono fun _ h => h.symm)⟩
  apply plot_congr (C := C) ((plot _ n S (fun y => ((h y).1,v y)) x rfl).mp ⟨ph.1,pv⟩)
  filter_upwards [ok,ev,eq] with y hy ey eqy
  have hm : (h y).1.val ∈ slab H.h i j := by
    change H.h (h y).1.val ∈ Icc i j
    rw [show H.h (h y).1.val = a from (h y).1.property]
    exact ha
  change H.flow.move (h y).1.val (v y).val = H.flow.move (g y) (t y)
  rw [ey,← eqy]
  exact ((travel _ hm _ (h y).2.property).2 _ hy.2).symm

theorem cont {Y : Type u} [TopologicalSpace Y] (g : Y → C.W.X) (t : Y → ℝ) (x : Y)
    (hg : ContinuousAt g x) (ht : ContinuousAt t x)
    (ok : ∀ᶠ y in 𝓝 x, g y ∈ slab H.h i j ∧ t y ∈ Icc i j) :
    ContinuousAt (fun y => H.flow.move (g y) (t y)) x := by
  classical
  obtain ⟨travel,test⟩ := H.flow.travel _ _ B.lo B.hi B.reg
  let a := H.h (g x)
  have ha : a ∈ Icc i j := ok.self_of_nhds.1
  let m := fun p : level H.h a × Icc i j => H.flow.move p.1.val p.2.val
  obtain ⟨emb,cov,plot⟩ := test a ha
  letI : Nonempty (level H.h a × Icc i j) := ⟨⟨g x,rfl⟩,⟨_,ha⟩⟩
  let h := Function.invFun m ∘ g
  have eq : m ∘ h =ᶠ[𝓝 x] g := by
    filter_upwards [ok] with y hy
    exact Function.invFun_eq (show g y ∈ range m by rw [show range m = _ from cov]; exact hy.1)
  let v := fun y => if e : t y ∈ Icc i j then (⟨_,e⟩ : Icc i j) else ⟨_,ha⟩
  have ev : ∀ᶠ y in 𝓝 x, (v y).val = t y := ok.mono fun y h => by simp only [v,dite_eq_left h.2]
  have ph : ContinuousAt h x := emb.isInducing.continuousAt_iff.mpr (hg.congr eq.symm)
  have pv : ContinuousAt v x := IsInducing.subtypeVal.continuousAt_iff.mpr
    (ht.congr (ev.mono fun _ h => h.symm))
  apply (emb.continuous.continuousAt.comp (f := fun y => ((h y).1,v y))
    (ph.fst.prodMk_nhds pv)).congr
  filter_upwards [ok,ev,eq] with y hy ey eqy
  have hm : (h y).1.val ∈ slab H.h i j := by
    change H.h (h y).1.val ∈ Icc i j
    rw [show H.h (h y).1.val = a from (h y).1.property]
    exact ha
  change H.flow.move (h y).1.val (v y).val = H.flow.move (g y) (t y)
  rw [ey,← eqy]
  exact ((travel _ hm _ (h y).2.property).2 _ hy.2).symm


end Band

namespace Data
variable (D : Data H p a l u b)

structure Passage (D : Data H p a l u b) (S : Set C.W.X) (t : C.W.X → ℝ) : Prop where
  smooth : IsSmoothReal C.W.smooth t
  source : S ⊆ slab H.h a b
  target : ∀ x ∈ S, t x ∈ Icc a b
  short : ∀ x ∈ S, near 1 (H.h x) (t x)
  lower : ∀ x ∈ S, D.V.v x = 0 → H.h x < H.h p → t x < H.h p
  upper : ∀ x ∈ S, D.V.v x = 0 → H.h p < H.h x → H.h p < t x
  middle : ∀ x ∈ S, (∀ᶠ y in 𝓝 x, D.V.v y = 0) → H.h x = H.h p → t =ᶠ[𝓝 x] H.h

namespace Passage
variable {D} {S : Set C.W.X} {t : C.W.X → ℝ} (P : Passage D S t)
include P

theorem casesAt {x} (hx : x ∈ S) :
    (t =ᶠ[𝓝 x] H.h) ∨ (∃ y, y.1.2.val < H.width.val ∧ C.side y = x) ∨
      ∃ i j, Band H i j ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ slab H.h i j ∧ t y ∈ Icc i j := by
  rcases D.V.localize x with z|h
  · have h := RegularSlab.scalarContinuous H.morse.1
    have ct := RegularSlab.scalarContinuous P.smooth
    rcases lt_trichotomy (H.h x) (H.h p) with lt|e|gt
    · obtain ⟨j,hj,le⟩ := exists_between (max_lt lt (P.lower _ hx z.self_of_nhds lt))
      obtain ⟨xj,tj⟩ := max_lt_iff.mp hj
      refine .inr (.inr ⟨a,j,⟨D.ha,le.le.trans (H.bounds p).2,?_⟩,?_⟩)
      · intro y hy hc
        have eq := D.only y ⟨hy.1,hy.2.trans (le.le.trans (D.cu.trans D.ub).le)⟩ hc
        exact le.not_ge (eq ▸ hy.2)
      · filter_upwards [h.continuousAt.eventually (gt_mem_nhds xj),
          ct.continuousAt.eventually (gt_mem_nhds tj)] with y hy i m
        exact ⟨⟨(P.source m).1,hy.le⟩,(P.target y m).1,i.le⟩
    · exact Or.inl (P.middle _ hx z e)
    · obtain ⟨i,le,hi⟩ := exists_between (lt_min gt (P.upper _ hx z.self_of_nhds gt))
      obtain ⟨ix,it⟩ := lt_min_iff.mp hi
      refine .inr (.inr ⟨i,b,⟨(H.bounds p).1.trans le.le,D.hb,?_⟩,?_⟩)
      · intro y hy hc
        have eq := D.only y ⟨((D.al.trans D.lc).le.trans le.le).trans hy.1,hy.2⟩ hc
        exact le.not_ge (eq ▸ hy.1)
      · filter_upwards [h.continuousAt.eventually (lt_mem_nhds ix),
          ct.continuousAt.eventually (lt_mem_nhds it)] with y hy j m
        exact ⟨⟨hy.le,(P.source m).2⟩,j.le,(P.target y m).2⟩
  exact .inr (.inl h)

theorem laws {x} (hx : x ∈ S) :
    let y := H.flow.move x (t x)
    H.h y = t x ∧ D.V.v y = D.V.v x ∧ H.flow.move y (H.h x) = x ∧
      (IsCritical C.W.smooth H.h y ↔ IsCritical C.W.smooth H.h x) ∧
      (IsCritical C.W.smooth H.h x → y = x) := by
  intro y
  rcases P.casesAt hx with e|⟨z,hz,rfl⟩|⟨i,j,B,m⟩
  · have ey : y = x := (congrArg (H.flow.move x) e.eq_of_nhds).trans (H.flow.stay x)
    rw [ey]
    exact ⟨e.eq_of_nhds.symm,rfl,H.flow.stay _,Iff.rfl,fun _ => rfl⟩
  · let v : unitInterval := ⟨_,Icc_subset_Icc D.ha D.hb (P.target _ hx)⟩
    obtain ⟨e,n,r⟩ := H.side z.1 hz z.2
    obtain ⟨e',n',r'⟩ := H.side z.1 hz v
    have ey : y = C.side (z.1,v) := r v
    rw [ey,e]
    exact ⟨e',D.V.along _ _ _,r' z.2,iff_of_false n' n,fun h => (n h).elim⟩
  · obtain ⟨h,m⟩ := m.self_of_nhds hx
    obtain ⟨e,f⟩ := (H.flow.travel _ _ B.lo B.hi B.reg).1 x h _ m
    have back : H.flow.move y (H.h x) = x := (f _ h).trans (H.flow.stay _)
    have hy : y ∈ slab H.h i j := show H.h y ∈ Icc i j by rw [show H.h y = _ from e]; exact m
    refine ⟨e,?_,back,iff_of_false (B.reg _ hy) (B.reg _ h),fun k => (B.reg _ h k).elim⟩
    rcases D.V.localize x with ex|⟨z,hz,ez⟩
    · rcases D.V.localize y with ey|⟨z,hz,ez⟩
      · exact ey.self_of_nhds.trans ex.self_of_nhds.symm
      let v : unitInterval := ⟨_,H.bounds x⟩
      have k : C.side (z.1,v) = x := ((H.side z.1 hz z.2).2.2 v).symm.trans
        ((congrArg (fun w => H.flow.move w (H.h x)) ez).trans back)
      exact (congrArg D.V.v ez.symm).trans ((D.V.along z.1 z.2 v).trans (congrArg D.V.v k))
    · let v : unitInterval := ⟨_,Icc_subset_Icc D.ha D.hb (P.target _ hx)⟩
      have k : y = C.side (z.1,v) := (congrArg (fun w => H.flow.move w (t x)) ez.symm).trans
        ((H.side z.1 hz z.2).2.2 v)
      exact (congrArg D.V.v k).trans ((D.V.along z.1 v z.2).trans (congrArg D.V.v ez))

theorem cont : ContinuousOn (fun x => H.flow.move x (t x)) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Continuous (t ∘ (Subtype.val : ↥S → C.W.X)) :=
    (RegularSlab.scalarContinuous P.smooth).comp continuous_subtype_val
  rcases P.casesAt x.property with e|⟨z,hz,ez⟩|⟨i,j,B,m⟩
  · apply continuous_subtype_val.continuousAt.congr
    filter_upwards [continuous_subtype_val.continuousAt.eventually e] with y hy
    exact (H.flow.stay y.val).symm.trans (congrArg (H.flow.move y.val) (Eq.symm hy))
  · have w := sideWindow (C := C) (f := H.h) (m := H.flow.move) (r := H.width)
      (fun z h => (H.side _ h z.2).1) (fun z h => (H.side _ h z.2).2.2) z hz
    rw [ez] at w
    exact w.cont Subtype.val (t ∘ Subtype.val) x rfl continuous_subtype_val.continuousAt
      ht.continuousAt (Eventually.of_forall fun y => Icc_subset_Icc D.ha D.hb
        (P.target _ y.property)) (P.short _ x.property)
  · exact B.cont Subtype.val (t ∘ Subtype.val) x continuous_subtype_val.continuousAt
      ht.continuousAt ((continuous_subtype_val.continuousAt.eventually m).mono
        fun y h => h y.property)

theorem plot {n : ℕ} {U : Set (ModelData.Euclidean n)} (g : U → C.W.X) (x : U)
    (hg : charts C.W.smooth U g x) (mem : ∀ y, g y ∈ S) :
    charts C.W.smooth U (fun y => H.flow.move (g y) (t (g y))) x := by
  have ht := RegularSlab.scalarPlot P.smooth hg
  rcases P.casesAt (mem x) with e|⟨z,hz,ez⟩|⟨i,j,B,m⟩
  · apply plot_congr (C := C) hg
    filter_upwards [hg.1.eventually e] with y hy
    exact (H.flow.stay _).symm.trans (congrArg (H.flow.move _) (Eq.symm hy))
  · have w := sideWindow (C := C) (f := H.h) (m := H.flow.move) (r := H.width)
      (fun z h => (H.side _ h z.2).1) (fun z h => (H.side _ h z.2).2.2) z hz
    rw [ez] at w
    exact w.plot g (t ∘ g) x rfl hg ht (Eventually.of_forall fun y =>
      Icc_subset_Icc D.ha D.hb (P.target _ (mem y))) (P.short _ (mem x))
  · exact B.smooth g (t ∘ g) x hg ht ((hg.1.eventually m).mono fun y h => h (mem y))

end Passage

theorem scalarPair {f g : C.W.X → ℝ} {G : ℝ × ℝ → ℝ} (sf : IsSmoothReal C.W.smooth f)
    (sg : IsSmoothReal C.W.smooth g) (sG : ContDiff ℝ ∞ G) :
    IsSmoothReal C.W.smooth (fun x => G (f x,g x)) := by
  intro x
  have prod : openProduct (charts C.W.smooth) (charts C.W.smooth) id :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  apply JointTopology.TraceMorse.descend prod (x := x)
  intro n S j y _ hj
  have hp : ambient (fun z => (f z,g z)) S j y :=
    (Quadratic.ambientPair j).mpr ⟨RegularSlab.scalarPlot sf hj,RegularSlab.scalarPlot sg hj⟩
  exact transfer hp isOpen_univ (mem_univ _) sG.contDiffOn .rfl

theorem scalarAffine {f : C.W.X → ℝ} (sf : IsSmoothReal C.W.smooth f) (l u a b : ℝ) :
    IsSmoothReal C.W.smooth (fun x => affine l u a b (f x)) :=
  scalarPair (C := C) (G := fun z => affine l u a b z.1) sf sf
    (by unfold affine; fun_prop)

theorem increasing (hl : l < u) (ha : a < b) : StrictMono (affine l u a b) := by
  intro x y h
  unfold affine
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.mpr hl)) (sub_pos.mpr ha)) _

def up (x : C.W.X) := D.J.vert.back (D.V.v x,affine l u a b (H.h x))
def down (x : C.W.X) := affine a b l u (D.h x)

theorem upEq (x) : D.J.F (D.V.v x,D.up x) = affine l u a b (H.h x) :=
  D.J.vert.undo (D.V.v x,affine l u a b (H.h x))

theorem upMem {x} (hx : x ∈ slab H.h l u) : D.up x ∈ Icc a b := by
  have h := affine_mem D.lu D.ab hx
  refine ⟨(D.J.strict (D.V.v x)).le_iff_le.mp ?_,(D.J.strict (D.V.v x)).le_iff_le.mp ?_⟩
  · rw [D.J.left,D.upEq]
    exact h.1
  · rw [D.J.right,D.upEq]
    exact h.2

theorem downMem {x} (hx : x ∈ slab H.h a b) : D.down x ∈ Icc l u :=
  affine_mem D.ab D.lu (show x ∈ slab D.h a b by
    change x ∈ slab (D.J.h D.V) a b
    rw [D.J.slabEq]; exact hx)

theorem upPass : Passage D (slab H.h l u) D.up where
  smooth := scalarPair D.V.sm (scalarAffine (C := C) H.morse.1 l u a b) D.J.vert.back_smooth
  source := preimage_mono (Icc_subset_Icc D.al.le D.ub.le)
  target _ := D.upMem
  short x hx := by
    have h := D.upMem hx
    constructor <;> linarith [hx.1,hx.2,h.1,h.2,D.al,D.ub,D.ha,D.hb]
  lower x _ z h := by
    apply (D.J.strict (D.V.v x)).lt_iff_lt.mp
    rw [D.upEq,z,D.J.middle.eq_of_nhds]
    exact increasing D.lu D.ab h
  upper x _ z h := by
    apply (D.J.strict (D.V.v x)).lt_iff_lt.mp
    rw [D.upEq,z,D.J.middle.eq_of_nhds]
    exact increasing D.lu D.ab h
  middle x _ z h := by
    have e := D.J.middle
    rw [show 𝓝 (H.h p) = 𝓝 (H.h x) from congrArg nhds h.symm] at e
    filter_upwards [z,(RegularSlab.scalarContinuous H.morse.1).continuousAt.eventually e] with y i j
    apply (D.J.strict (D.V.v y)).injective
    dsimp only
    rw [D.upEq,i]
    exact j.symm

theorem downPass : Passage D (slab H.h a b) D.down where
  smooth := scalarAffine (C := C) D.morse.1 a b l u
  source := Subset.rfl
  target x hx := Icc_subset_Icc D.al.le D.ub.le (D.downMem hx)
  short x hx := by
    have h := D.downMem hx
    constructor <;> linarith [hx.1,hx.2,h.1,h.2,D.al,D.ub,D.ha,D.hb]
  lower x _ z h := by
    have e := D.J.strict (D.V.v x) h
    change D.h x < D.J.F (D.V.v x,H.h p) at e
    rw [z,D.J.middle.eq_of_nhds] at e
    exact (increasing D.ab D.lu e).trans_eq (affine_inv D.lu D.ab _)
  upper x _ z h := by
    have e := D.J.strict (D.V.v x) h
    change D.J.F (D.V.v x,H.h p) < D.h x at e
    rw [z,D.J.middle.eq_of_nhds] at e
    exact (affine_inv D.lu D.ab _).symm.trans_lt (increasing D.ab D.lu e)
  middle x _ z h := by
    have e := D.J.middle
    rw [show 𝓝 (H.h p) = 𝓝 (H.h x) from congrArg nhds h.symm] at e
    filter_upwards [z,(RegularSlab.scalarContinuous H.morse.1).continuousAt.eventually e] with y i j
    change affine a b l u (D.J.F (D.V.v y,H.h y)) = H.h y
    change D.J.F (0,H.h y) = _ at j
    rw [i,j,affine_inv D.lu D.ab]

def expand (x) := H.flow.move x (D.up x)
def compress (x) := H.flow.move x (D.down x)

theorem time {x} (hx : x ∈ slab H.h l u) : D.h (D.expand x) = affine l u a b (H.h x) := by
  obtain ⟨tm,v,_⟩ := D.upPass.laws hx
  change D.J.F (D.V.v (H.flow.move x (D.up x)),H.h (H.flow.move x (D.up x))) = _
  rw [tm,v,D.upEq]

theorem big : MapsTo D.expand (slab H.h l u) (slab H.h a b) := by
  intro x hx
  change H.h (H.flow.move x (D.up x)) ∈ Icc a b
  rw [(D.upPass.laws hx).1]
  exact D.upMem hx

theorem small : MapsTo D.compress (slab H.h a b) (slab H.h l u) := by
  intro x hx
  change H.h (H.flow.move x (D.down x)) ∈ Icc l u
  rw [(D.downPass.laws hx).1]
  exact D.downMem hx

theorem gf : LeftInvOn D.compress D.expand (slab H.h l u) := by
  intro x hx
  unfold compress down
  rw [D.time hx,affine_inv D.lu D.ab]
  exact (D.upPass.laws hx).2.2.1

theorem fg : RightInvOn D.compress D.expand (slab H.h a b) := by
  intro x hx
  obtain ⟨tm,v,back,_⟩ := D.downPass.laws hx
  have eq : D.up (D.compress x) = H.h x := by
    apply (D.J.strict (D.V.v (D.compress x))).injective
    dsimp only
    rw [D.upEq,compress,tm,v,down,affine_inv D.ab D.lu]
    rfl
  unfold expand
  rw [eq]
  exact back

theorem expansionPlot {n : ℕ} {S : Set (ModelData.Euclidean n)} (g : S → C.W.X) (x : S)
    (mem : ∀ y, g y ∈ slab H.h l u) :
    charts C.W.smooth S (D.expand ∘ g) x ↔ charts C.W.smooth S g x := by
  refine ⟨fun h => ?_,fun h => D.upPass.plot g x h mem⟩
  apply plot_congr (C := C) (D.downPass.plot (D.expand ∘ g) x h (fun y => D.big (mem y)))
  exact Eventually.of_forall fun y => D.gf (mem y)

def stretch (K : Height C) (e : K.h = D.h) : Stretch H K l u a b where
  small := D.lu
  large := ⟨D.ha,D.ab,D.hb⟩
  F := D.expand
  G := D.compress
  toBig := by rw [e,h,D.J.slabEq]; exact D.big
  toSmall := by rw [e,h,D.J.slabEq]; exact D.small
  gf := D.gf
  fg := by rw [e,h,D.J.slabEq]; exact D.fg
  cf := D.upPass.cont
  cg := by rw [e,h,D.J.slabEq]; exact D.downPass.cont
  plot := D.expansionPlot
  time x hx := by rw [e]; exact D.time hx
  critical x hx := by
    rw [e,D.crit]
    exact (D.upPass.laws hx).2.2.2.1
  index x hx k idx := by
    have hc : IsCritical C.W.smooth H.h x := by
      obtain ⟨i,A,B,h,_⟩ := idx
      exact ⟨i,A,h.1⟩
    rw [e,show D.expand x = x from (D.upPass.laws hx).2.2.2.2 hc]
    exact D.index idx
  side := by
    obtain ⟨w,wh,hw⟩ := D.V.near
    refine ⟨w,fun y hy i j _ eq => ?_⟩
    obtain ⟨ht,_,mv⟩ := H.side y (hy.trans_le wh) i
    have h : D.up (C.side (y,i)) = j.val := by
      apply (D.J.strict (D.V.v (C.side (y,i)))).injective
      dsimp only
      rw [D.upEq,ht,hw _ hy,D.J.vert.fixed _ _ (.inl (le_abs_self _))]
      exact eq.symm
    unfold expand
    rw [h]
    exact mv j

end Data

theorem elementary (C : Region.{u} d) : Elementary C := by
  apply elementaryOfStretch
  intro H a b p ha hb lo hi hp only
  obtain ⟨V⟩ := depth H
  filter_upwards [Radial.tiny lo hi one_pos] with t ht
  obtain ⟨pt,al,ub,_⟩ := ht
  have pos : 0 < t^2 := by positivity
  have lc := sub_lt_self (H.h p) pos
  have cu := lt_add_of_pos_right (H.h p) pos
  obtain ⟨J⟩ := clock ha al lc cu ub hb
  let D : Data H p a (H.h p-t^2) (H.h p+t^2) b :=
    ⟨ha,hb,al,lc,cu,ub,hp,only,J,V⟩
  obtain ⟨K,e⟩ := D.height
  exact ⟨K,D.earlier K e,D.future K e,⟨D.stretch K e⟩⟩

end Reheight
end IndexGeometry.TOP08.SideMorse.Trace

namespace IndexGeometry.TOP08.SideMorse
universe u

theorem decompose : decomposeType.{u} := by
  intro d C H
  exact Trace.assemble (Trace.Reheight.elementary C) H

end IndexGeometry.TOP08.SideMorse
