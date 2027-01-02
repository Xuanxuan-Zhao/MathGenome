import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBeltCount
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BeltCancellation

noncomputable section
namespace IndexGeometry.TOP08.LayerPair
open JointTopology HandleData MorseData Crossing SideMorse TestSphere LayerRows LayerPosition Set
open JointTopology.Surgery.SDeckAction.Spec

variable {d q r k i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}
set_option maxHeartbeats 1200000

variable {D : Model J b} {A : Belt.Sphere D.M k} {T : Sheet R (i+1) j}

lemma Represents.image (h : Represents D A T) :
    D.inc '' range A.incl = range (axis T) := by
  obtain ⟨e,_,eq⟩ := h
  rw [← range_comp,show ⇑D.inc ∘ A.incl = axis T ∘ e from funext eq,
    range_comp,e.surjective.range_eq,image_univ]

lemma Represents.mem (h : Represents D A T) (x : D.M) :
    x ∈ range A.incl ↔ D.inc x ∈ range (axis T) := by
  rw [← h.image]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,e⟩; exact D.emb.injective e ▸ hy⟩

lemma Represents.transverse {B : Belt.Sphere D.M (D.M.dim-q)}
    {C : Belt.Sphere D.M q} {F : Sheet R (j+1) q} {U : Sheet R (q+1) j}
    (hB : Represents D B F) (hC : Represents D C U)
    (dim : q+j = d) (hf : Marked J b F) (hu : Marked J b U) (reg : Regular F U) :
    ∀ x, PositionSpec.transverse C.domain D.M C.incl B.toStratum x := by
  obtain ⟨e,ce,he⟩ := hB
  obtain ⟨f,cf,hf'⟩ := hC
  exact (transfer D F U dim hf hu
    ⟨B.toStratum,by rw [B.dim,D.dim]; omega,e,ce,he⟩
    ⟨C.toStratum,C.dim,f,cf,hf'⟩).mp reg

variable {W : Window J q (r+1)} {M : GEO12.Manifold} {N : Model J W.b}
  {P : Belt.Passage M N.M R.W.X q W.n} {l : Fin W.n ≃ ↥W.faces}
  {U : Sheet R (q+1) (r+1)} {C : Belt.Sphere N.M q}

lemma hits_eq (hl : ∀ i, Represents N (P.belts i) (l i).val)
    (hc : Represents N C U) :
    Hits W U = N.inc '' (⋃ i, range C.incl ∩ range (P.belts i).incl) := by
  ext z
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨G,hg,hG⟩ := mem_iUnion₂.mp h
    rw [← hc.image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨i,hi⟩ := l.surjective ⟨G,hg⟩
    refine ⟨x,mem_iUnion.mpr ⟨i,hx,(hl i).mem x |>.mpr ?_⟩,rfl⟩
    rw [hi]
    exact hG
  rintro ⟨x,hx,rfl⟩
  obtain ⟨i,ha,hb⟩ := mem_iUnion.mp hx
  exact ⟨(hc.mem x).mp ha,mem_iUnion₂.mpr ⟨_,(l i).property,((hl i).mem x).mp hb⟩⟩

theorem finite_hits (dim : q+(r+2) = d+1)
    (hl : ∀ i, Represents N (P.belts i) (l i).val)
    (hc : Represents N C U) (hu : Marked J W.b U)
    (reg : ∀ G ∈ W.faces, Regular G U) : (Hits W U).Finite := by
  rw [hits_eq hl hc]
  apply Set.Finite.image
  apply Set.finite_iUnion
  intro i
  exact Belt.finite_crossings (by rw [N.dim]; omega)
    ((hl i).transverse hc (by omega) ((Longitude.markedWalls W.low).2 _ (l i).property)
      hu (reg _ (l i).property))

def Points {L : GEO12.Manifold} {n : ℕ} (A : Belt.Sphere L q)
    (B : Fin n → Belt.Sphere L k) := ⋃ i, range A.incl ∩ range (B i).incl

lemma single {F : Sheet R (r+2) q} (hf : F ∈ W.faces)
    (hl : ∀ i, Represents N (P.belts i) (l i).val)
    (hc : Represents N C U) (hu : Marked J W.b U)
    (reg : ∀ G ∈ W.faces, Regular G U)
    {x : N.M} (only : ∀ y ∈ Points C P.belts, y = x)
    (hit : x ∈ range C.incl ∩ range (P.belts (l.symm ⟨F,hf⟩)).incl) :
    Cross F U ∧ ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis U)) := by
  have rep (G) (hg : G ∈ W.faces) : Represents N (P.belts (l.symm ⟨G,hg⟩)) G := by
    simpa using hl (l.symm ⟨G,hg⟩)
  have hx := ((rep F hf).mem x).mp hit.2
  obtain ⟨t,ht⟩ := (hc.mem x).mp hit.1
  obtain ⟨e,he,et,hX⟩ := reg F hf t (ht.symm ▸ hx)
  constructor
  · refine ⟨e,he,fun s => ?_,hX⟩
    rw [← et]
    refine ⟨fun hs => ?_,by rintro rfl; rwa [ht]⟩
    have m : axis U s ∈ range (axis U) := mem_range_self s
    rw [← hc.image] at m
    obtain ⟨y,hy,ey⟩ := m
    have eq := only y (mem_iUnion.mpr ⟨_,hy,((rep F hf).mem y).mpr (ey.symm ▸ hs)⟩)
    exact (Longitude.embeddedAxis hu.1).injective (ey.symm.trans ((congrArg N.inc eq).trans ht.symm))
  intro G hg ne
  apply disjoint_left.mpr
  intro z hz h
  rw [← hc.image] at h
  obtain ⟨y,hy,rfl⟩ := h
  have hG := ((rep G hg).mem y).mpr hz
  have eq := only y (mem_iUnion.mpr ⟨_,hy,hG⟩)
  subst y
  exact disjoint_left.mp (P.apart (fun h => ne (congrArg Subtype.val (l.symm.injective h)))) hG hit.2

open PositionSpec
section
variable {L : GEO12.Manifold} {Y : Type} [TopologicalSpace Y] {n m : ℕ}
  {Q : Belt.Passage M L Y q n} {S : Belt.Sphere L q}
  {O : Fin m → Belt.Sphere L q} {a : Fin n} {x y : L}

/-- No global orientation is used once the frame path on the first strip is built. -/
lemma remove_local [ConnectedSpace M] (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (iso : Belt.IsoOnLoops Q.incoming)
    (tr : ∀ z, transverse S.domain L S.incl (Q.belts a).toStratum z)
    (lab : Belt.SameLabel Q.upper S (Q.belts a) x y)
    (p : Belt.PairStrips S (Q.belts a) x y (Belt.forbidden Q a O))
    (opp : Belt.Filled Q a O p → Whitney.Opposite p.first.sheet p.second.sheet) :
    Belt.Removal S (Q.belts a) (Belt.forbidden Q a O) x y := by
  obtain ⟨g⟩ := Belt.thicken_strips p hq (by omega) (by omega)
    (p.corner hq (by omega) (by omega) tr)
  obtain ⟨d⟩ := g.shrink (Belt.forbidden_closed Q a O)
  obtain ⟨b⟩ := d.band
  obtain ⟨f⟩ := b.fill hn hq hd iso lab
  exact f.remove hn hq hd tr (opp f)
end
section
variable {X L : Type*} [DecidableEq X] [DecidableEq L]
    (label : X → L) (sign : X → ℤ)

/-- Labels consist of a belt and a sheet. Counting individually over
each sheet is essential when the fundamental group is nontrivial. -/
def Incidences (s : Finset X) (target : L) : Prop :=
  ∀ l, (∑ x ∈ s, if label x = l then sign x else 0) = if target = l then 1 else 0

theorem pairOrSingle (s : Finset X) (target : L)
    (unit : ∀ x ∈ s, sign x = 1 ∨ sign x = -1) (h : Incidences label sign s target) :
    (∃ x, s = {x} ∧ label x = target ∧ sign x = 1) ∨
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ label x = label y ∧ sign x = -sign y := by
  by_cases pair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ label x = label y ∧ sign x = -sign y
  · exact .inr pair
  left
  have unique (x) (hx : x ∈ s) :
      label x = target ∧ sign x = 1 ∧ ∀ y ∈ s, label y = label x → y = x := by
    let t := s.filter (fun y => label y = label x)
    have mem : x ∈ t := Finset.mem_filter.mpr ⟨hx,rfl⟩
    have pos : 0 < t.card := Finset.card_pos.mpr ⟨x,mem⟩
    have same (y) (hy : y ∈ t) : sign y = sign x := by
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hy
      by_contra ne
      have u := unit x hx
      have v := unit y m
      exact pair ⟨y,m,x,hx,fun a => ne (congrArg sign a),e,by omega⟩
    have eq := h (label x)
    rw [← Finset.sum_filter,Finset.sum_congr (Eq.refl t) same,Finset.sum_const,
      nsmul_eq_mul] at eq
    have u := unit x hx
    have c : t.card = 1 ∧ label x = target ∧ sign x = 1 := by
      rcases u with u|u <;> rw [u] at eq <;> simp only [mul_one,mul_neg] at eq <;>
        split at eq <;> first | omega | exact ⟨by omega,by exact Eq.symm (by assumption),by omega⟩
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp c.1
    refine ⟨c.2.1,c.2.2,fun y hy e => ?_⟩
    have my : y ∈ t := Finset.mem_filter.mpr ⟨hy,e⟩
    rw [hz,Finset.mem_singleton] at my mem
    exact my.trans mem.symm
  have nonempty : s.Nonempty := by
    by_contra hn
    have ht := h target
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at ht
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨e,u,one⟩ := unique x hx
  refine ⟨x,?_,e,u⟩
  ext y
  rw [Finset.mem_singleton]
  exact ⟨fun hy => one y hy ((unique y hy).1.trans e.symm),fun hxy => hxy.symm ▸ hx⟩
end

section
variable {L : GEO12.Manifold} {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
  {n m : ℕ} {Q : Belt.Passage M L Y q n} {S : Belt.Sphere L q}
  {O : Fin m → Belt.Sphere L q} {a : Fin n} {x y : L}

lemma strips (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (dis : Disjoint (range S.incl) (Belt.unionOf O))
    (ot : ∀ j i x, transverse (O j).domain L (O j).incl (Q.belts i).toStratum x)
    (tr : ∀ i x, transverse S.domain L S.incl (Q.belts i).toStratum x)
    (ne : x ≠ y) (hx : x ∈ range S.incl ∩ range (Q.belts a).incl)
    (hy : y ∈ range S.incl ∩ range (Q.belts a).incl) :
    Nonempty (Belt.PairStrips S (Q.belts a) x y (Belt.forbidden Q a O)) := by
  have dim : L.dim = q+(L.dim-q) := by omega
  have fin (i) := Belt.finite_crossings (A := S) (B := Q.belts i) dim (tr i)
  have avoid {z : L} (hz : z ∈ range (Q.belts a).incl)
      (h : z ∈ Belt.forbidden Q a O) : z ∈ Belt.unionOf O := by
    refine h.resolve_right ?_
    intro e
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp e
    exact disjoint_left.mp (Q.apart hi) hit hz
  apply Belt.pair_strips hq (by omega) ne hx hy (fin a) _ _
    (fun h => disjoint_left.mp dis hx.1 (avoid hx.2 h))
    (fun h => disjoint_left.mp dis hy.1 (avoid hy.2 h))
  · apply (Set.finite_iUnion fin).subset
    rintro z ⟨hz,h⟩
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (Or.resolve_left h (disjoint_left.mp dis hz))
    exact mem_iUnion.mpr ⟨i,hz,hi⟩
  · apply (Set.finite_iUnion (fun j => Belt.finite_crossings
      (A := O j) (B := Q.belts a) dim (ot j a))).subset
    rintro z ⟨hz,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (avoid hz h)
    exact mem_iUnion.mpr ⟨j,hj,hz⟩

def Meets {B : Belt.Sphere L k} (f : C(S.domain,E)) (g : C(B.domain,E)) (z : L) :=
  ∃ u v, S.incl u = z ∧ B.incl v = z ∧ f u = g v

lemma match_lifts [SimplyConnectedSpace E] {p : E → Y} (hp : regularCover p)
    {f : C(S.domain,E)} {g : C((Q.belts a).domain,E)}
    (hf : p ∘ f = Q.upper ∘ S.incl) (hg : p ∘ g = Q.upper ∘ (Q.belts a).incl)
    (hx : Meets (S := S) (B := Q.belts a) f g x)
    (hy : Meets (S := S) (B := Q.belts a) f g y) :
    Belt.SameLabel Q.upper S (Q.belts a) x y := by
  refine ⟨E,inferInstance,inferInstance,p,P202.Topology.covering_to_library hp.1,
    f,g,hf,hg,?_⟩
  intro z hz
  rcases (show z = x ∨ z = y from hz) with rfl|rfl
  · exact hx
  · exact hy
end

variable {others : Fin W.m → Belt.Sphere N.M q} {u : Fin W.m ≃ ↥W.nextFeet}

lemma models_disjoint (hc : Represents N C U)
    (ho : ∀ j, Represents N (others j) (u j).val)
    (dis : Disjoint (range (axis U)) (Axes W)) :
    Disjoint (range C.incl) (Belt.unionOf others) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact disjoint_left.mp dis ((hc.mem x).mp hx)
    (mem_iUnion₂.mpr ⟨_,(u j).property,((ho j).mem x).mp hj⟩)

open scoped Classical in
theorem reduce [ConnectedSpace M]
    (hn : 6 ≤ d+1) (hq : 2 ≤ q) (hd : q+4 ≤ d+1) (dim : q+(r+2) = d+1)
    {F : Sheet R (r+2) q} (hf : F ∈ W.faces)
    (hu : Marked J W.b U) (dis : Disjoint (range (axis U)) (Axes W))
    (reg : ∀ G ∈ W.faces, Regular G U)
    (ot : ∀ V ∈ W.nextFeet, ∀ G ∈ W.faces, Regular G V)
    (iso : Belt.IsoOnLoops P.incoming)
    (hl : ∀ i, Represents N (P.belts i) (l i).val)
    (hc : Represents N C U) (ho : ∀ j, Represents N (others j) (u j).val)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → R.W.X}
    (hp : regularCover p)
    (f : C(C.domain,E)) (g : ∀ i, deckGroup p → C((P.belts i).domain,E))
    (pf : p ∘ f = P.upper ∘ C.incl)
    (pg : ∀ i t, p ∘ g i t = P.upper ∘ (P.belts i).incl)
    (s : Finset N.M) (pts : ∀ x, x ∈ Points C P.belts ↔ x ∈ s)
    (label : N.M → Fin W.n × deckGroup p) (sign : N.M → ℤ)
    (lifted : ∀ x ∈ s, Meets (S := C) (B := P.belts (label x).1) f
      (g (label x).1 (label x).2) x)
    (unit : ∀ x ∈ s, sign x = 1 ∨ sign x = -1)
    (t : deckGroup p) (count : Incidences label sign s (l.symm ⟨F,hf⟩,t))
    (compare : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → label x = label y → sign x = -sign y →
      ∀ w : Belt.PairStrips C (P.belts (label x).1) x y (Belt.forbidden P (label x).1 others),
        Belt.Filled P (label x).1 others w → Whitney.Opposite w.first.sheet w.second.sheet) :
    (Hits W U).Finite ∧
    ((Cross F U ∧ ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis U))) ∨
      ∃ i x y, x ≠ y ∧ x ∈ range C.incl ∩ range (P.belts i).incl ∧
        y ∈ range C.incl ∩ range (P.belts i).incl ∧
        Belt.SameLabel P.upper C (P.belts i) x y ∧
        Belt.Removal C (P.belts i) (Belt.forbidden P i others) x y) := by
  refine ⟨finite_hits dim hl hc hu reg,?_⟩
  have hit (x) (hx : x ∈ s) : x ∈ range C.incl ∩ range (P.belts (label x).1).incl := by
    obtain ⟨v,w,hv,hw,_⟩ := lifted x hx
    exact ⟨⟨v,hv⟩,⟨w,hw⟩⟩
  rcases pairOrSingle label sign s _ unit count with ⟨x,rfl,e,_⟩|⟨x,hx,y,hy,ne,e,opp⟩
  · left
    apply single hf hl hc hu reg (x := x)
    · exact fun y h => Finset.mem_singleton.mp ((pts y).mp h)
    · have h := hit x (Finset.mem_singleton_self x)
      rw [e] at h
      exact h
  right
  have h := hit y hy
  have m := lifted y hy
  rw [← e] at h m
  have lab := match_lifts (Q := P) (S := C) (a := (label x).1) hp pf (pg _ _) (lifted x hx) m
  refine ⟨_,x,y,ne,hit x hx,h,lab,?_⟩
  have bound : q+3 ≤ N.M.dim := by rw [N.dim]; omega
  have tr := fun i => (hl i).transverse hc (by omega)
    ((Longitude.markedWalls W.low).2 _ (l i).property) hu (reg _ (l i).property)
  have tr' := fun j i => (hl i).transverse (ho j) (by omega)
    ((Longitude.markedWalls W.low).2 _ (l i).property)
    ((Longitude.markedWalls W.high).1 _ (u j).property) (ot _ (u j).property _ (l i).property)
  obtain ⟨w⟩ := strips hq bound (models_disjoint hc ho dis) tr' tr ne (hit x hx) h
  exact remove_local (by omega) hq bound iso (tr _) lab w (compare x hx y hy ne e opp w)


variable {E : Type} [TopologicalSpace E] {p : E → R.W.X}

lemma lift_belt (hp : regularCover p) (hd : q+3 ≤ N.M.dim) (i : Fin W.n) :
    ∃ g : C((P.belts i).domain,E), p ∘ g = P.upper ∘ (P.belts i).incl := by
  let B := P.belts i
  obtain ⟨e⟩ := B.sphere
  letI : SimplyConnectedSpace (P202Specs.SpheresDisks.sphere (N.M.dim-q)) :=
    (P202.Topology.spheresSimplyConnected _ (by omega)).2
  letI : SimplyConnectedSpace B.domain := e.toHomotopyEquiv.simplyConnectedSpace
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace
    B.domain.presentation.topologicalManifold
  let h : C(B.domain,R.W.X) := ⟨P.upper ∘ B.incl,P.upper.continuous.comp B.embedded.1.1.continuous⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty B.domain)
  obtain ⟨z,hz⟩ := hp.1.1 (h x)
  obtain ⟨a,⟨_,ha⟩,_⟩ := (P202.Topology.covering_to_library hp.1).existsUnique_continuousMap_lifts
    h x z hz
  exact ⟨a,ha⟩

lemma assign_labels (hp : regularCover p) (hd : q+3 ≤ N.M.dim)
    (f : C(C.domain,E)) (pf : p ∘ f = P.upper ∘ C.incl) (i₀ : Fin W.n) :
    ∃ (g : ∀ i, deckGroup p → C((P.belts i).domain,E))
      (label : N.M → Fin W.n × deckGroup p),
      (∀ i t, p ∘ g i t = P.upper ∘ (P.belts i).incl) ∧
      (∀ i t v, g i t v = t.val (g i 1 v)) ∧
      ∀ x ∈ Points C P.belts, Meets (S := C) (B := P.belts (label x).1) f
        (g (label x).1 (label x).2) x := by
  classical
  choose a ha using lift_belt (P := P) hp hd
  let g (i : Fin W.n) (t : deckGroup p) : C((P.belts i).domain,E) :=
    ⟨t.val ∘ a i,t.val.continuous.comp (a i).continuous⟩
  have pick (x : N.M) : ∃ w : Fin W.n × deckGroup p, x ∈ Points C P.belts →
      Meets (S := C) (B := P.belts w.1) f (g w.1 w.2) x := by
    by_cases h : x ∈ Points C P.belts
    · obtain ⟨i,⟨v,hv⟩,u,hu⟩ := mem_iUnion.mp h
      have eq : p (a i u) = p (f v) := by
        change (p ∘ a i) u = (p ∘ f) v
        rw [ha,pf,Function.comp_apply,Function.comp_apply,hv,hu]
      obtain ⟨t,ht⟩ := hp.2 _ _ eq
      exact ⟨(i,t),fun _ => ⟨v,u,hv,hu,ht.symm⟩⟩
    exact ⟨(i₀,1),fun m => False.elim (h m)⟩
  choose label hit using pick
  exact ⟨g,label,fun i t => funext fun v => (t.property _).trans (congrFun (ha i) v),fun _ _ _ => rfl,hit⟩

lemma unique_label [SimplyConnectedSpace E] (hp : regularCover p)
    {f : C(C.domain,E)} {g : ∀ i, deckGroup p → C((P.belts i).domain,E)}
    (act : ∀ i t v, g i t v = t.val (g i 1 v))
    {x : N.M} {a b : Fin W.n × deckGroup p}
    (ha : Meets (S := C) (B := P.belts a.1) f (g a.1 a.2) x)
    (hb : Meets (S := C) (B := P.belts b.1) f (g b.1 b.2) x) : a = b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  obtain ⟨v,w,hv,hw,e⟩ := ha
  obtain ⟨v',w',hv',hw',e'⟩ := hb
  have hij : i = j := by
    by_contra ne
    exact disjoint_left.mp (P.apart ne) (show x ∈ _ from ⟨w,hw⟩) ⟨w',hw'⟩
  subst j
  have ev := C.embedded.2.injective (hv.trans hv'.symm)
  have ew := (P.belts i).embedded.2.injective (hw.trans hw'.symm)
  subst v'
  subst w'
  have eq : g i s w = g i t w := e.symm.trans e'
  rw [act i s,act i t] at eq
  have same := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
    s.val.continuous t.val.continuous (funext fun z => (s.property z).trans (t.property z).symm)
    (g i 1 w) eq
  exact Prod.ext rfl (Subtype.ext (Homeomorph.ext (congrFun same)))

open CategoryTheory in
lemma lift_axis (hc : Represents N C U) (upper : P.upper = N.inc)
    {z : Classes p W} (hz : AxisClass p W U z) :
    ∃ (f : C(C.domain,E)) (h : SpherePair q ⟶ LevelPair p W)
      (e : C.domain ≃ₜ HandleData.Sphere (q+1)),
      p ∘ f = P.upper ∘ C.incl ∧ (∀ v, f v = (h.map (e v)).val) ∧
      (∀ v, N.inc (C.incl v) = axis U (e v)) ∧
      (∀ v, matchesAt (charts C.domain.presentation) (ambient Subtype.val) e v) ∧
      ∃ w, P202Specs.LocalOrientation.IsGenerator ℤ w ∧ DiskCopies.pushH q h w = z := by
  obtain ⟨e,ce,he⟩ := hc
  obtain ⟨h,w,gen,ph,eq⟩ := hz
  let f : C(C.domain,E) :=
    ⟨fun v => (h.map (e v)).val,continuous_subtype_val.comp (h.map.hom.continuous.comp e.continuous)⟩
  refine ⟨f,h,e,?_,fun _ => rfl,he,ce,w,gen,eq⟩
  rw [upper]
  exact funext fun v => (ph (e v)).trans (he v).symm

end IndexGeometry.TOP08.LayerPair

namespace IndexGeometry.TOP08.LayerPair.Degree
open CategoryTheory Topology Set Filter JointTopology DiskCopies DiskSpec
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open LocalDegree ChartSignSpec
open private JointTopology.BeltCount.sumLocal JointTopology.BeltCount.other
  JointTopology.BeltCount.cont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBeltCount
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {X : Type} [TopologicalSpace X] {k : ℕ} {P : Set X} {B T : Pair.{0}}

/-- Evaluate a single summand using only a neighborhood and its normal coordinate.
The other factor of the neighborhood need not be a disk. -/
lemma contribution [T1Space X] (d : supportedPair X P ⟶ T) (u : B ⟶ T)
    [IsIso (pushH k u)] (n : B ⟶ punctured k)
    (htB : ∀ w, u.map w ∈ T.subspace → w ∈ B.subspace)
    (hu : IsEmbedding u.map) (x : P) (a : Chart k x.val)
    (near : ∀ᶠ y in 𝓝 x.val, d.map y ∈ range u.map)
    (f : X → E k) (hf : ∀ y w, d.map y = u.map w → f y = n.map w)
    (hz : ∀ y : P, f y.val = 0)
    (L : E k ≃L[ℝ] E k) (hg : Germ (f ∘ a.e) L)
    (e : OpenPartialHomeomorph (E k) (E k)) (he : 0 ∈ e.source)
    (ee : ⇑e = f ∘ a.e)
    (z : SupportedGroup ℤ X P k) (o : H (punctured k) k)
    (s t : ℤˣ) (hs : Signed ℤ a s (restrictPoint ℤ x.property k z))
    (ht : Signed ℤ (BeltCount.standard k) t o) :
    ∃ w : SupportedGroup ℤ X P k,
      restrictPoint ℤ x.property k w = restrictPoint ℤ x.property k z ∧
      (∀ y : P, x ≠ y → restrictPoint ℤ y.property k w = 0) ∧
      (pushH k d ≫ inv (pushH k u) ≫ pushH k n) w =
        (s.val * t.val * LinearSignSpec.sign L) • o := by
  classical
  have hn := (a.e.continuousAt a.mem).eventually
    (show ∀ᶠ y in 𝓝 (a.e 0), d.map y ∈ range u.map by rw [a.center]; exact near)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp
    (inter_mem (a.e.open_source.mem_nhds a.mem) (inter_mem (e.open_source.mem_nhds he) hn))
  let A : Patch (E k) := ⟨U,ho,h0⟩
  have sub : A.carrier ⊆ a.e.source := fun _ h => (hU h).1
  have mem (v : A.cut.excised.space) : v.val ∈ U := not_not.mp v.property
  have nz (v : A.cut.excised.space) (hv : v.val ≠ (0 : E k)) : f (a.e v.val) ≠ 0 := by
    intro h
    exact hv (e.injOn (hU (mem v)).2.1 he (by rw [ee,hg.1]; exact h))
  let m : A.cut.excised ⟶ supportedPair X P :=
    ⟨(a.param A sub).map,fun v hv hy => nz v hv (hz ⟨_,hy⟩)⟩
  have exist (v : A.cut.excised.space) : ∃ w, u.map w = d.map (a.e v.val) :=
    (hU (mem v)).2.2
  choose l hl using exist
  have cl : Continuous l := hu.continuous_iff.mpr (by
    rw [show u.map ∘ l = d.map ∘ m.map from funext hl]
    exact d.map.hom.continuous.comp m.map.hom.continuous)
  let j : A.cut.excised ⟶ B :=
    ⟨TopCat.ofHom ⟨l,cl⟩,by
      intro v hv
      apply htB (l v)
      rw [hl]
      exact d.mapsTo (m.mapsTo hv)⟩
  have square : m ≫ d = j ≫ u := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun v => (hl v).symm)
  let F := relativeHomologyFunctor ℤ ℤ (k : ℤ)
  obtain ⟨_,_,⟨eq,deg⟩,_⟩ :=
    (localDegree ℤ k X (E k) x.val 0 a (BeltCount.standard k) f (hz x)
      (JointTopology.BeltCount.cont a f hg.2.1) L hg).2 A sub (j ≫ n)
      (fun v => (hf _ _ (hl v).symm).symm)
  obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective (F.map (a.param A sub))).mp
    (by infer_instance) (restrictPoint ℤ x.property k z)
  refine ⟨F.map m v,?_,fun y h => JointTopology.BeltCount.other h a A m (fun _ => rfl) v,?_⟩
  · change (F.map m ≫ F.map (pointMap x.property)) v = _
    rw [← F.map_comp]
    exact hv
  · have val := (deg s t _ _ hs ht).1
    rw [← hv,← ModuleCat.comp_apply,eq] at val
    change (F.map m ≫ F.map d ≫ inv (F.map u) ≫ F.map n) v = _
    rw [← Category.assoc,← F.map_comp,square,F.map_comp,Category.assoc,
      IsIso.hom_inv_id_assoc,← F.map_comp]
    exact val


/-- Sum the local degrees on one sheet. Only the source needs compactness. -/
theorem count [CompactSpace X] [T2Space X] (cl : IsClosed P)
    (d : supportedPair X P ⟶ T) (u : B ⟶ T)
    [IsIso (pushH k u)] (n : B ⟶ punctured k)
    (htB : ∀ w, u.map w ∈ T.subspace → w ∈ B.subspace)
    (hu : IsEmbedding u.map)
    (near : ∀ x : P, ∀ᶠ y in 𝓝 x.val, d.map y ∈ range u.map)
    (f : X → E k) (hf : ∀ y w, d.map y = u.map w → f y = n.map w)
    (hz : ∀ y : P, f y.val = 0)
    (a : ∀ x : P, Chart k x.val) (reg : ∀ x, BeltCount.transverse (a x) f)
    (z : SupportedGroup ℤ X P k) (o : H (punctured k) k)
    (s : P → ℤˣ) (t : ℤˣ)
    (hs : ∀ x : P, Signed ℤ (a x) (s x) (restrictPoint ℤ x.property k z))
    (ht : Signed ℤ (BeltCount.standard k) t o) :
    ∃ (fin : P.Finite) (L : P → E k ≃L[ℝ] E k),
      (∀ x, Germ (f ∘ (a x).e) (L x)) ∧
      letI := fin.fintype
      (pushH k d ≫ inv (pushH k u) ≫ pushH k n) z =
        (∑ x, (s x).val * t.val * LinearSignSpec.sign (L x)) • o := by
  classical
  obtain ⟨fin,invAt⟩ := BeltCount.regular P cl f a (fun x => ⟨hz x,reg x⟩)
  choose L hL using invAt
  refine ⟨fin,L,fun x => (hL x).1,?_⟩
  letI := fin.fintype
  let R := pushH k d ≫ inv (pushH k u) ≫ pushH k n
  have terms (x : P) := contribution d u n htB hu x (a x) (near x) f hf hz
    (L x) (hL x).1 (hL x).2.choose (hL x).2.choose_spec.1 (hL x).2.choose_spec.2
    z o (s x) t (hs x) ht
  choose w hw using terms
  rw [JointTopology.BeltCount.sumLocal fin z w (fun x => (hw x).1) (fun x => (hw x).2.1)]
  change R.hom (∑ x, w x) = _
  refine (map_sum R.hom w Finset.univ).trans ?_
  let times : ℤ →+ H (punctured k) k := ⟨⟨fun m => m • o,zero_zsmul o⟩,fun m n => add_zsmul o m n⟩
  refine Eq.trans ?_ (map_sum times (fun x : P => (s x).val * t.val * LinearSignSpec.sign (L x)) Finset.univ).symm
  exact Finset.sum_congr rfl fun x _ => (hw x).2.2

end IndexGeometry.TOP08.LayerPair.Degree

namespace IndexGeometry.TOP08.LayerPair
open JointTopology HandleData SideMorse TestSphere LayerRows LayerPosition Set Filter Topology
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.CrossingProof
open CategoryTheory DiskCopies DiskSpec P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}
  {W : Window J q (r+1)} {Y : Type} [TopologicalSpace Y] {p : Y → R.W.X}
  {F : Sheet R (r+2) q}

lemma coverHausdorff (hp : regularCover p) : T2Space Y := by
  let := R.W.smooth.topologicalManifold.hausdorff
  have c := P202.Topology.covering_to_library hp.1
  constructor
  intro x y ne
  by_cases h : p x = p y
  · exact c.isSeparatedMap x y h ne
  obtain ⟨U,V,ou,ov,hx,hy,dis⟩ := t2_separation h
  exact ⟨_,_,ou.preimage c.continuous,ov.preimage c.continuous,hx,hy,dis.preimage p⟩

structure FaceLift (p : Y → R.W.X) (W : Window J q (r+1)) (F : Sheet R (r+2) q) where
  map : C(Wall (r+2) q,(LevelPair p W).space)
  proj : ∀ w, p (map w).val = F w

set_option synthInstance.maxHeartbeats 100000
lemma extend_axis (hp : regularCover p) (mark : Marked J W.b F)
    (a : C(HandleData.Sphere (r+2),Y)) (ha : ∀ v, p (a v) = axis F v) :
    ∃ h : FaceLift p W F, ∀ v, (h.map (v,Crossing.disk 0)).val = a v := by
  let c := P202.Topology.covering_to_library hp.1
  let scale (z : unitInterval × Wall (r+2) q) : Disk q :=
    ⟨z.1.val • z.2.2.val,by
      rw [norm_smul,Real.norm_of_nonneg z.1.property.1]
      exact mul_le_one₀ z.1.property.2 (norm_nonneg _) z.2.2.property⟩
  let H : C(unitInterval × Wall (r+2) q,R.W.X) :=
    ⟨fun z => F (z.2.1,scale z),mark.1.continuous.comp
      (continuous_snd.fst.prodMk (((continuous_fst.subtype_val).smul continuous_snd.snd.subtype_val).subtype_mk _))⟩
  let g : C(Wall (r+2) q,Y) := ⟨fun w => a w.1,a.continuous.comp continuous_fst⟩
  have start (w) : H (0,w) = p (g w) := by
    refine Eq.trans ?_ (ha w.1).symm
    exact congrArg (fun z => F (w.1,z)) (Subtype.ext (by simp [scale,disk_zero]))
  let L := c.liftHomotopy H g start
  have pr (t w) : p (L (t,w)) = H (t,w) := congrFun (c.liftHomotopy_lifts H g start) (t,w)
  have last (w) : p (L (1,w)) = F w := by
    rw [pr]
    exact congrArg (fun z => F (w.1,z)) (Subtype.ext (by simp [scale]))
  let m : C(Wall (r+2) q,(LevelPair p W).space) :=
    ⟨fun w => ⟨L (1,w),show p (L (1,w)) ∈ Cut W from
      (last w).symm ▸ mark.2.1 (mem_range_self w)⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨⟨m,last⟩,fun v => ?_⟩
  let w : Wall (r+2) q := (v,Crossing.disk 0)
  have path : Continuous (fun t => L (t,w)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have fix (t) : p (L (t,w)) = F w := by
    rw [pr]
    exact congrArg (fun z => F (w.1,z)) (Subtype.ext (by simp [scale,w,disk_zero]))
  exact (c.const_of_comp path (fun t s => (fix t).trans (fix s).symm) 1 0).trans
    (c.liftHomotopy_zero H g start w)


namespace FaceLift
variable (h : FaceLift p W F)

lemma embedding (hp : regularCover p) (mark : Marked J W.b F) : IsEmbedding h.map := by
  have c := (P202.Topology.covering_to_library hp.1).continuous
  apply IsEmbedding.of_comp h.map.continuous
    (c.comp (continuous_subtype_val : Continuous (Subtype.val : fullLift p (Cut W) → Y)))
  rw [show (p ∘ Subtype.val) ∘ h.map = F from funext h.proj]
  exact mark.1

lemma neighborhood (hp : regularCover p) (mark : Marked J W.b F)
    (N : Model J W.b) (dim : r+1+q = d) (v : HandleData.Sphere (r+2)) :
    range h.map ∈ 𝓝 (h.map (v,Crossing.disk 0)) := by
  let w : Wall (r+2) q := (v,Crossing.disk 0)
  let c := P202.Topology.covering_to_library hp.1
  obtain ⟨U,op,mem,inj⟩ := c.isLocalHomeomorph.isLocallyInjective (h.map w).val
  let a : (LevelPair p W).space → N.M := fun x => N.equiv.symm ⟨p x.val,x.property⟩
  have ca : Continuous a := N.equiv.symm.continuous.comp
    ((c.continuous.comp continuous_subtype_val).subtype_mk _)
  have val (x) : N.inc (a x) = p x.val :=
    congrArg Subtype.val (N.equiv.apply_symm_apply ⟨p x.val,x.property⟩)
  have eq : a (h.map w) = lift N mark w :=
    N.emb.injective ((val _).trans ((h.proj w).trans (lift_eq mark w).symm))
  have nb : lift N mark '' {z | (h.map z).val ∈ U} ∈ 𝓝 (a (h.map w)) := by
    rw [eq,← (lift_emb N mark).map_nhds_of_mem w (mem_interior_iff_mem_nhds.mp (room N mark dim v))]
    exact image_mem_map ((continuous_subtype_val.comp h.map.continuous).continuousAt
      (op.mem_nhds mem))
  filter_upwards [ca.continuousAt nb,continuous_subtype_val.continuousAt (op.mem_nhds mem)]
    with x hx hu
  obtain ⟨z,hz,ez⟩ := hx
  exact ⟨z,Subtype.ext (inj hz hu ((h.proj z).trans ((lift_eq mark z).symm.trans
    ((congrArg N.inc ez).trans (val x)))))⟩

def center : Set (LevelPair p W).space :=
  range (fun v => h.map (v,Crossing.disk 0))

def target : Pair.{0} := ⟨(LevelPair p W).space,h.centerᶜ⟩

def restrict (hf : F ∈ W.faces) : LevelPair p W ⟶ h.target :=
  ⟨𝟙 _,by
    intro x hx
    rintro ⟨v,e⟩
    apply hx.2
    exact mem_iUnion₂.mpr ⟨F,hf,v,(h.proj _).symm.trans (congrArg (fun z => p z.val) e)⟩⟩

def wall (r q : ℕ) : Pair.{0} :=
  ⟨TopCat.of (Wall (r+2) q), {x | x.2.val ≠ 0}⟩

def normal (r q : ℕ) : wall r q ⟶ punctured q :=
  ⟨TopCat.ofHom ⟨fun w : Wall (r+2) q => w.2.val,continuous_snd.subtype_val⟩,fun _ h => h⟩

lemma away (hp : regularCover p) (mark : Marked J W.b F) (w : Wall (r+2) q) :
    h.map w ∈ h.target.subspace ↔ w.2.val ≠ 0 := by
  constructor
  · intro out eq
    exact out ⟨w.1,congrArg h.map (Prod.ext rfl (Subtype.ext (disk_zero.trans eq.symm)))⟩
  · rintro ne ⟨v,e⟩
    exact ne ((congrArg (fun z : Wall (r+2) q => z.2.val)
      ((h.embedding hp mark).injective e).symm).trans disk_zero)

def includeWall (hp : regularCover p) (mark : Marked J W.b F) : wall r q ⟶ h.target :=
  ⟨TopCat.ofHom h.map,fun w hw => (h.away hp mark w).mpr hw⟩

lemma excise (hp : regularCover p) (mark : Marked J W.b F)
    (N : Model J W.b) (dim : r+1+q = d) :
    IsIso (pushH q (h.includeWall hp mark)) := by
  let := coverHausdorff hp
  letI : T2Space (LevelPair p W).space := inferInstanceAs (T2Space (fullLift p (Cut W)))
  let := (show CompactSpace (HandleData.Sphere (r+2)) from Surgery.Radial.sphereCompact)
  have cl : IsClosed h.center := (isCompact_range
    (h.map.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  let U := interior (range h.map)
  have eq : h.map '' (h.map ⁻¹' U) = U := image_preimage_eq_of_subset interior_subset
  apply Cocore.neighborhoodIso _ (h.embedding hp mark) (h.away hp mark)
    (isOpen_ne_fun continuous_snd.subtype_val continuous_const) cl.isOpen_compl
    (h.map ⁻¹' U) (isOpen_interior.preimage h.map.continuous)
  · exact eq.symm ▸ (show IsOpen U from isOpen_interior)
  · intro x hx
    rintro ⟨v,rfl⟩
    exact hx ⟨_,mem_interior_iff_mem_nhds.mpr (h.neighborhood hp mark N dim v),rfl⟩


open P202Specs.SpheresDisks P202Specs.LocalOrientation

def fiber (v : HandleData.Sphere (r+2)) : diskPair q ⟶ wall r q :=
  ⟨TopCat.ofHom ⟨fun z => (v,OneLayer.coord q z),
    continuous_const.prodMk (continuous_subtype_val.subtype_mk _)⟩,
    fun _ hz => (intoLocal q).mapsTo hz⟩

def read (hp : regularCover p) (hf : F ∈ W.faces)
    (N : Model J W.b) (dim : r+1+q = d) : Classes p W ⟶ H (punctured q) q :=
  let mark := (layerMarkings W.low).2 F hf
  letI := h.excise hp mark N dim
  pushH q (h.restrict hf) ≫ inv (pushH q (h.includeWall hp mark)) ≫ pushH q (normal r q)

lemma meridian_generator (z : H (diskPair q) q) (gen : IsGenerator ℤ z) :
    IsGenerator ℤ (pushH q (intoLocal q) z) := by
  have iso : IsIso (pushH q (intoLocal q)) := by
    have := DiskProduct.diskToLocal ℤ q
    exact (quasiIsoAt_iff_isIso_homologyMap _ (q : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal q)) (q : ℤ))
  exact DiskCopies.pullGenerator (asIso (pushH q (intoLocal q))).toLinearEquiv.symm z gen

lemma read_same (hp : regularCover p) (hf : F ∈ W.faces)
    (N : Model J W.b) (dim : r+1+q = d) (v : HandleData.Sphere (r+2))
    (c : diskPair q ⟶ LevelPair p W) (hc : ∀ z, p (c.map z).val = F (v,OneLayer.coord q z))
    (hit : ∃ z, c.map z ∈ h.center) (z : H (diskPair q) q) :
    h.read hp hf N dim (pushH q c z) = pushH q (intoLocal q) z := by
  let mark := (layerMarkings W.low).2 F hf
  obtain ⟨x,w,e⟩ := hit
  have eq := mark.1.injective (((h.proj _).symm.trans
    (congrArg (fun a => p a.val) e)).trans (hc x))
  let g := fiber (q := q) v ≫ h.includeWall hp mark
  letI : ContractibleSpace (diskPair q).space :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  have same := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
    (continuous_subtype_val.comp c.map.hom.continuous)
    (continuous_subtype_val.comp g.map.hom.continuous)
    (funext fun y => (hc y).trans (h.proj _).symm) x
    (congrArg Subtype.val (e.symm.trans (congrArg h.map eq)))
  have square : c ≫ h.restrict hf = g :=
    PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (congrFun same y))
  letI := h.excise hp mark N dim
  let A := relativeHomologyFunctor ℤ ℤ (q : ℤ)
  change (A.map c ≫ A.map (h.restrict hf) ≫ inv (A.map (h.includeWall hp mark)) ≫
    A.map (normal r q)) z = _
  unfold g at square
  rw [← Category.assoc,← A.map_comp,square,A.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,
    ← A.map_comp]
  rfl

lemma read_miss (hp : regularCover p) (hf : F ∈ W.faces)
    (N : Model J W.b) (dim : r+1+q = d)
    (c : diskPair q ⟶ LevelPair p W) (miss : ∀ z, c.map z ∉ h.center)
    (z : H (diskPair q) q) :
    h.read hp hf N dim (pushH q c z) = 0 := by
  have hz : pushH q (c ≫ h.restrict hf) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    exact miss
  let mark := (layerMarkings W.low).2 F hf
  letI := h.excise hp mark N dim
  change (pushH q c ≫ pushH q (h.restrict hf) ≫ inv (pushH q (h.includeWall hp mark)) ≫ pushH q (normal r q)) z = 0
  rw [← Category.assoc]
  unfold pushH at hz ⊢
  rw [← Functor.map_comp,hz,Limits.zero_comp]
  rfl

end FaceLift

open Filter Topology P202Specs.LocalOrientation
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
open private JointTopology.LocalDegree.gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

def atPoint (x : HandleData.Sphere (q+1)) :
    SpherePair q ⟶ localPair (HandleData.Sphere (q+1)) x :=
  ⟨𝟙 _,fun _ hx => False.elim hx⟩

open P202Specs.SingularChains HomologicalComplex in
lemma local_generator (hq : 1 ≤ q) (x : HandleData.Sphere (q+1))
    (z : H (SpherePair q) q) (gen : IsGenerator ℤ z) :
    IsGenerator ℤ (pushH q (atPoint x) z) := by
  let Q := localPair (HandleData.Sphere (q+1)) x
  let a : HandleData.Sphere (q+1) ≃ₜ P202Specs.SpheresDisks.sphere q :=
    Homeomorph.setCongr (by ext; simp; rfl)
  let b : Q.sub ≃ₜ E q :=
    (a.subtype (fun y => (show y ≠ x ↔ a y ≠ a x from a.injective.ne_iff.symm))).trans
      (P202.AlexanderDuality.spherePuncturedHomeomorph q (a x))
  letI : Nonempty Q.sub := b.toEquiv.nonempty
  letI : ContractibleSpace Q.sub := b.contractibleSpace
  haveI := P202.AlexanderDuality.contractibleSubspace_projection_isIso ℤ Q q hq
  letI : IsEmpty (SpherePair q).sub := ⟨fun v => v.property⟩
  let e := P202.LocalOrientation.emptySubspaceHomologyIso ℤ (SpherePair q) q
  obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective z
  have hv := (JointTopology.LocalDegree.gen_iff ℤ e.hom v).mp gen
  change IsGenerator ℤ (homologyMap (relativeMap HandleBoundary.K (atPoint x)) _
    (homologyMap (projection HandleBoundary.K _) _ v))
  rw [← ModuleCat.comp_apply,← homologyMap_comp,projection_map,
    show (atPoint x).map = 𝟙 _ from rfl,HandleBoundary.K.map_id,Category.id_comp]
  exact (JointTopology.LocalDegree.gen_iff ℤ _ _).mpr hv

def coordinate (F : Sheet R (r+2) q) (T : Sheet R (q+1) (r+1))
    (x : HandleData.Sphere (q+1)) : V q :=
  open scoped Classical in
  if h : ∃ w, F w = axis T x then h.choose.2.val else 0

lemma coordinate_eq {b : ℝ} (mark : Marked J b F) {T : Sheet R (q+1) (r+1)}
    {x : HandleData.Sphere (q+1)} {w} (e : F w = axis T x) :
    coordinate F T x = w.2.val := by
  have h : ∃ w, F w = axis T x := ⟨w,e⟩
  unfold coordinate
  rw [dif_pos h,mark.1.injective (h.choose_spec.trans e.symm)]

lemma coordinates (N : Model J W.b) (dim : q+(r+1) = d) (mark : Marked J W.b F)
    {T : Sheet R (q+1) (r+1)} (mt : Marked J W.b T) (reg : Regular F T)
    (x : HandleData.Sphere (q+1)) (hit : axis T x ∈ range (axis F)) :
    ∃ a : LocalDegree.Chart q x, Crossing.Chart a.e.symm ∧
      BeltCount.transverse a (coordinate F T) := by
  obtain ⟨e,he,xe,X,near,sur⟩ := reg x hit
  obtain ⟨y,hy⟩ := hit
  obtain ⟨b,hb,yb⟩ := JointTopology.Surgery.centered y
  obtain ⟨Y,_,sm,n,_⟩ := normalDerivative N mark mt dim hb he
    (by rw [← xe,yb,hy])
  have eq : coordinate F T ∘ e.symm =ᶠ[𝓝 (0 : V q)] X := by
    filter_upwards [near] with v hv
    obtain ⟨w,h,e'⟩ := hv
    exact (coordinate_eq mark h).trans e'.symm
  have eq' : coordinate F T ∘ e.symm =ᶠ[𝓝 (0 : V q)] Y := by
    filter_upwards [n] with v hv
    obtain ⟨w,h,e'⟩ := hv
    exact (coordinate_eq mark h).trans e'.symm
  exact ⟨⟨e.symm,he.1,xe.symm⟩,he,(sm.of_le (by simp)).congr_of_eventuallyEq eq',
    by change Function.Surjective (fderiv ℝ (coordinate F T ∘ e.symm) 0); rw [eq.fderiv_eq]; exact sur⟩


open LocalDegree ChartSignSpec
variable {T : Sheet R (q+1) (r+1)}

def SignAt (F : Sheet R (r+2) q) (T : Sheet R (q+1) (r+1))
    (z : H (SpherePair q) q) (t : ℤˣ) (x : HandleData.Sphere (q+1)) (m : ℤ) : Prop :=
  ∃ (a : LocalDegree.Chart q x) (s : ℤˣ) (L : E q ≃L[ℝ] E q),
    Crossing.Chart a.e.symm ∧ Signed ℤ a s (pushH q (atPoint x) z) ∧
    Germ (coordinate F T ∘ a.e) L ∧ m = s.val * t.val * LinearSignSpec.sign L

lemma SignAt.unit {z : H (SpherePair q) q} {t : ℤˣ} {x m} (h : SignAt F T z t x m) :
    m = 1 ∨ m = -1 := by
  obtain ⟨a,s,L,_,_,_,rfl⟩ := h
  unfold LinearSignSpec.sign
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    rcases Int.units_eq_one_or t with rfl|rfl <;> split <;> norm_num

namespace FaceLift
variable (h : FaceLift p W F)

def contacts (c : SpherePair q ⟶ LevelPair p W) : Set (HandleData.Sphere (q+1)) :=
  {x | c.map x ∈ h.center}

lemma count_axis (hp : regularCover p) (hf : F ∈ W.faces)
    (N : Model J W.b) (dim : r+1+q = d) (hq : 1 ≤ q)
    (mt : Marked J W.b T) (reg : Regular F T)
    (c : SpherePair q ⟶ LevelPair p W) (hc : ∀ x, p (c.map x).val = axis T x)
    (z : H (SpherePair q) q) (gen : IsGenerator ℤ z)
    (o : H (punctured q) q) (t : ℤˣ) (ht : Signed ℤ (BeltCount.standard q) t o) :
    ∃ (fin : (h.contacts c).Finite) (sign : h.contacts c → ℤ),
      (∀ x, SignAt F T z t x.val (sign x)) ∧
      letI := fin.fintype
      h.read hp hf N dim (pushH q c z) = (∑ x, sign x) • o := by
  classical
  let := coverHausdorff hp
  letI : T2Space (LevelPair p W).space := inferInstanceAs (T2Space (fullLift p (Cut W)))
  let := (show CompactSpace (HandleData.Sphere (r+2)) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (HandleData.Sphere (q+1)) from Surgery.Radial.sphereCompact)
  let mark := (layerMarkings W.low).2 F hf
  let P := h.contacts c
  have cl : IsClosed h.center := (isCompact_range
    (h.map.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have closed : IsClosed P := cl.preimage c.map.hom.continuous
  let i : SpherePair q ⟶ supportedPair (HandleData.Sphere (q+1)) P :=
    ⟨𝟙 _,fun _ hx => False.elim hx⟩
  let b : supportedPair (HandleData.Sphere (q+1)) P ⟶ h.target :=
    ⟨c.map,fun _ hy => hy⟩
  let u := h.includeWall hp mark
  have eq (x) (w : Wall (r+2) q) (e : c.map x = h.map w) : F w = axis T x :=
    (h.proj w).symm.trans ((congrArg (fun y => p y.val) e.symm).trans (hc x))
  have hit (x : P) : axis T x.val ∈ range (axis F) := by
    obtain ⟨v,ev⟩ := x.property
    exact ⟨v,eq _ _ ev.symm⟩
  have hz (x : P) : coordinate F T x.val = 0 := by
    obtain ⟨v,ev⟩ := x.property
    exact (coordinate_eq mark (eq _ _ ev.symm)).trans disk_zero
  have near (x : P) : ∀ᶠ y in 𝓝 x.val, b.map y ∈ range u.map := by
    obtain ⟨v,ev⟩ := x.property
    have nb := h.neighborhood hp mark N dim v
    change h.map (v,Crossing.disk 0) = c.map x.val at ev
    rw [ev] at nb
    exact c.map.hom.continuous.continuousAt nb
  choose a ha using fun x : P => coordinates N (by omega) mark mt reg x.val (hit x)
  choose s hs using fun x : P => Incidence.signedOfGenerator (a x) (local_generator hq x.val z gen)
  have signs (x : P) : Signed ℤ (a x) (s x) (restrictPoint ℤ x.property q (pushH q i z)) := by
    change Signed _ _ _ ((pushH q i ≫ pushH q (pointMap x.property)) z)
    unfold pushH
    rw [← Functor.map_comp]
    exact hs x
  letI := h.excise hp mark N dim
  obtain ⟨fin,L,germ,total⟩ := Degree.count closed b u (normal r q)
    (fun w => (h.away hp mark w).mp) (h.embedding hp mark) near (coordinate F T)
    (fun y w e => coordinate_eq mark (eq y w e)) hz a (fun x => (ha x).2)
    (pushH q i z) o s t signs ht
  refine ⟨fin,fun x => (s x).val * t.val * LinearSignSpec.sign (L x),
    fun x => ⟨a x,s x,L x,(ha x).1,hs x,germ x,rfl⟩,?_⟩
  have square : c ≫ h.restrict hf = i ≫ b := rfl
  change (pushH q c ≫ pushH q (h.restrict hf) ≫ inv (pushH q u) ≫ pushH q (normal r q)) z = _
  unfold pushH
  rw [← Category.assoc,← Functor.map_comp,square,Functor.map_comp,Category.assoc]
  exact total

end FaceLift

open scoped Classical in
lemma assemble {X A L : Type} [DecidableEq L] (s : Finset X) (label : X → L) (target : L)
    (P : L → Set A) (fin : ∀ i, (P i).Finite) (j : A → X) (inj : Function.Injective j)
    (onto : ∀ x ∈ s, ∃ a, j a = x)
    (mem : ∀ i a, a ∈ P i ↔ j a ∈ s ∧ label (j a) = i)
    (value : ∀ i, P i → ℤ)
    (sum : ∀ i, letI := (fin i).fintype
      (∑ a, value i a) = if target = i then 1 else 0) :
    ∃ sign : X → ℤ, Incidences label sign s target ∧
      ∀ i (a : P i), sign (j a.val) = value i a := by
  classical
  let sign (x : X) : ℤ :=
    if h : ∃ a, j a = x ∧ a ∈ P (label x) then
      value (label x) ⟨h.choose,h.choose_spec.2⟩ else 0
  have eq (i) (a : P i) : sign (j a.val) = value i a := by
    have hi := ((mem i a.val).mp a.property).2
    have h : ∃ b, j b = j a.val ∧ b ∈ P (label (j a.val)) :=
      ⟨a.val,rfl,hi.symm ▸ a.property⟩
    unfold sign
    rw [dif_pos h]
    apply congrArg (fun z : Σ i, P i => value z.1 z.2) (a₁ := ⟨label (j a.val),⟨h.choose,h.choose_spec.2⟩⟩) (a₂ := ⟨i,a⟩)
    apply Sigma.ext hi
    exact (Subtype.heq_iff_coe_eq (by intro x; simp only [hi])).mpr (inj h.choose_spec.1)
  refine ⟨sign,fun i => ?_,eq⟩
  letI := (fin i).fintype
  rw [← Finset.sum_filter,← sum i]
  symm
  apply Finset.sum_bij (fun a _ => j a.val)
  · exact fun a _ => Finset.mem_filter.mpr ((mem i _).mp a.property)
  · exact fun _ _ _ _ e => Subtype.ext (inj e)
  · intro x hx
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨a,rfl⟩ := onto x m
    exact ⟨⟨a,(mem i a).mpr ⟨m,e⟩⟩,Finset.mem_univ _,rfl⟩
  · exact fun a _ => (eq i a).symm
variable {M : GEO12.Manifold} {N : Model J W.b}
    {P : Belt.Passage M N.M R.W.X q W.n}
    {l : Fin W.n ≃ ↥W.faces}

abbrev Label (W : Window J q (r+1)) (p : Y → R.W.X) := Fin W.n × deckGroup p

/-- For each belt lift, keep the same parametrization when extending across its normal disk. -/
structure Family (P : Belt.Passage M N.M R.W.X q W.n)
    (l : Fin W.n ≃ ↥W.faces) (p : Y → R.W.X) where
  g : ∀ i, deckGroup p → C((P.belts i).domain,Y)
  proj : ∀ i t, p ∘ g i t = P.upper ∘ (P.belts i).incl
  act : ∀ i t v, g i t v = t.val (g i 1 v)
  e : ∀ i, (P.belts i).domain ≃ₜ HandleData.Sphere (r+2)
  axis_eq : ∀ i v, N.inc ((P.belts i).incl v) = axis (l i).val (e i v)
  face : ∀ a : Label W p, FaceLift p W (l a.1).val
  at_axis : ∀ a v, ((face a).map (v,Crossing.disk 0)).val = g a.1 a.2 ((e a.1).symm v)

namespace Family

lemma build (hp : regularCover p) (upper : P.upper = N.inc)
    (hl : ∀ i, Represents N (P.belts i) (l i).val)
    (g : ∀ i, deckGroup p → C((P.belts i).domain,Y))
    (pg : ∀ i t, p ∘ g i t = P.upper ∘ (P.belts i).incl)
    (act : ∀ i t v, g i t v = t.val (g i 1 v)) :
    ∃ D : Family P l p, D.g = g := by
  choose e he using hl
  have ext (a : Label W p) : ∃ h : FaceLift p W (l a.1).val,
      ∀ v, (h.map (v,Crossing.disk 0)).val = g a.1 a.2 ((e a.1).symm v) := by
    apply extend_axis hp ((layerMarkings W.low).2 _ (l a.1).property)
      ((g a.1 a.2).comp ⟨(e a.1).symm,(e a.1).symm.continuous⟩)
    intro v
    change (p ∘ g a.1 a.2) ((e a.1).symm v) = _
    rw [pg,upper,Function.comp_apply,(he _).2,Homeomorph.apply_symm_apply]
  choose h hh using ext
  exact ⟨⟨g,pg,act,e,fun i => (he i).2,h,hh⟩,rfl⟩

variable (D : Family P l p)

lemma center_iff (a : Label W p) (x : (LevelPair p W).space) :
    x ∈ (D.face a).center ↔ x.val ∈ range (D.g a.1 a.2) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(D.at_axis a v).symm⟩
  rintro ⟨v,hv⟩
  refine ⟨D.e a.1 v,Subtype.ext ?_⟩
  rw [D.at_axis,Homeomorph.symm_apply_apply,hv]

lemma central_unique [SimplyConnectedSpace Y] (hp : regularCover p)
    (upper : P.upper = N.inc) {a b : Label W p} {x : (LevelPair p W).space}
    (ha : x ∈ (D.face a).center) (hb : x ∈ (D.face b).center) : a = b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  obtain ⟨v,hv⟩ := (D.center_iff _ _).mp ha
  obtain ⟨w,hw⟩ := (D.center_iff _ _).mp hb
  have down (i) (s) (v) (e : D.g i s v = x.val) : (P.belts i).incl v = N.equiv.symm
      ⟨p x.val,x.property⟩ := by
    apply N.emb.injective
    rw [← show P.upper ((P.belts i).incl v) = N.inc ((P.belts i).incl v) by rw [upper]]
    exact ((congrFun (D.proj i s) v).symm.trans (congrArg p e)).trans
      (congrArg Subtype.val (N.equiv.apply_symm_apply ⟨p x.val,x.property⟩)).symm
  have eq := (down i s v hv).trans (down j t w hw).symm
  have ij : i = j := by
    by_contra ne
    exact disjoint_left.mp (P.apart ne) (mem_range_self v) ⟨w,eq.symm⟩
  subst j
  have vw := (P.belts i).embedded.2.injective eq
  subst w
  have same : D.g i s v = D.g i t v := hv.trans hw.symm
  rw [D.act i s,D.act i t] at same
  have eqg := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
    s.val.continuous t.val.continuous (funext fun z => (s.property z).trans (t.property z).symm)
    (D.g i 1 v) same
  exact Prod.ext rfl (Subtype.ext (Homeomorph.ext (congrFun eqg)))

open P202Specs.SpheresDisks in
open scoped Classical in
lemma read_meridian [SimplyConnectedSpace Y] (hp : regularCover p)
    (upper : P.upper = N.inc) (dim : r+1+q = d) (hf : F ∈ W.faces)
    {z : Classes p W} (mer : Meridian p W F z) :
    ∃ (t : deckGroup p) (o : H (punctured q) q), IsGenerator ℤ o ∧
      ∀ a : Label W p, (D.face a).read hp (l a.1).property N dim z =
        (if (l.symm ⟨F,hf⟩,t) = a then (1:ℤ) else 0) • o := by
  classical
  obtain ⟨v,c,w,gen,hc,rfl⟩ := mer
  let i := l.symm ⟨F,hf⟩
  have fi : (l i).val = F := congrArg Subtype.val (l.apply_symm_apply ⟨F,hf⟩)
  let x : disk q := ⟨0,by simp⟩
  have zero : OneLayer.coord q x = Crossing.disk 0 := Subtype.ext disk_zero.symm
  have eq : p (D.g i 1 ((D.e i).symm v)) = p (c.map x).val := by
    change (p ∘ D.g i 1) ((D.e i).symm v) = _
    rw [hc,zero,D.proj]
    simp only [Function.comp_apply,upper,D.axis_eq,Homeomorph.apply_symm_apply,fi,axis]
  obtain ⟨t,ht⟩ := hp.2 _ _ eq
  let a₀ : Label W p := (i,t)
  have hit : c.map x ∈ (D.face a₀).center :=
    (D.center_iff a₀ _).mpr ⟨_,(D.act i t _).trans ht⟩
  refine ⟨t,_,FaceLift.meridian_generator w gen,fun a => ?_⟩
  split
  · next e =>
      rw [one_smul]
      apply FaceLift.read_same _ hp _ N dim v c
      · intro y
        rw [← e]
        exact (hc y).trans (congrFun fi.symm _)
      · exact ⟨x,by rw [← e]; exact hit⟩
  · next ne =>
      rw [zero_smul]
      apply FaceLift.read_miss
      intro y hy
      obtain ⟨u,hu⟩ := hy
      have eq' := (hc y).symm.trans ((congrArg (fun a => p a.val) hu.symm).trans
        ((D.face a).proj (u,Crossing.disk 0)))
      have same := freeSeparate W.low F hf _ (l a.1).property _ _ eq'
      rw [← same] at eq'
      have ey := (layerMarkings W.low).2 F hf
      have yx : y = x := Subtype.ext (show (OneLayer.coord q y).val = 0 from
        (congrArg (fun z => z.2.val) (ey.1.injective eq')).trans disk_zero)
      subst y
      exact ne (D.central_unique hp upper hit ⟨u,hu⟩)


variable {C : Belt.Sphere N.M q}

lemma contacts_iff (upper : P.upper = N.inc) (a : Label W p)
    (c : SpherePair q ⟶ LevelPair p W) (hc : ∀ x, p (c.map x).val = axis T x)
    (e : C.domain ≃ₜ HandleData.Sphere (q+1)) (he : ∀ v, N.inc (C.incl v) = axis T (e v))
    (f : C(C.domain,Y)) (ef : ∀ v, f v = (c.map (e v)).val)
    (x : HandleData.Sphere (q+1)) :
    x ∈ (D.face a).contacts c ↔
      Meets (S := C) (B := P.belts a.1) f (D.g a.1 a.2) (C.incl (e.symm x)) := by
  change c.map x ∈ (D.face a).center ↔ _
  rw [D.center_iff]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨_,v,rfl,N.emb.injective ?_,by rw [ef,e.apply_symm_apply,hv]⟩
    have eq := (congrFun (D.proj a.1 a.2) v).symm.trans ((congrArg p hv).trans (hc x))
    rw [Function.comp_apply,upper] at eq
    rwa [he,e.apply_symm_apply]
  rintro ⟨u,v,hu,_,eq⟩
  have eu := C.embedded.2.injective hu
  subst u
  rw [ef,e.apply_symm_apply] at eq
  exact ⟨v,eq.symm⟩

open scoped Classical in
theorem signed_counts [SimplyConnectedSpace Y] (hp : regularCover p)
    (upper : P.upper = N.inc) (dim : r+1+q = d) (hq : 1 ≤ q) (hf : F ∈ W.faces)
    (mt : Marked J W.b T) (reg : ∀ G ∈ W.faces, Regular G T)
    (c : SpherePair q ⟶ LevelPair p W) (hc : ∀ x, p (c.map x).val = axis T x)
    (e : C.domain ≃ₜ HandleData.Sphere (q+1)) (he : ∀ v, N.inc (C.incl v) = axis T (e v))
    (f : C(C.domain,Y)) (ef : ∀ v, f v = (c.map (e v)).val)
    (z : H (SpherePair q) q) (gen : IsGenerator ℤ z) (mer : Meridian p W F (pushH q c z))
    (s : Finset N.M) (pts : ∀ x, x ∈ Points C P.belts ↔ x ∈ s)
    (label : N.M → Label W p)
    (lifted : ∀ x ∈ s, Meets (S := C) (B := P.belts (label x).1) f
      (D.g (label x).1 (label x).2) x) :
    ∃ (sign : N.M → ℤ) (g : deckGroup p) (t : ℤˣ),
      Incidences label sign s (l.symm ⟨F,hf⟩,g) ∧
      (∀ x ∈ s, sign x = 1 ∨ sign x = -1) ∧
      ∀ x ∈ s, ∀ v, C.incl v = x →
        SignAt (l (label x).1).val T z t (e v) (sign x) := by
  classical
  obtain ⟨g,o,go,eval⟩ := D.read_meridian hp upper dim hf mer
  obtain ⟨t,ht⟩ := Incidence.signedOfGenerator (BeltCount.standard q) go
  choose fin value spec using fun a : Label W p =>
    (D.face a).count_axis hp (l a.1).property N dim hq mt (reg _ (l a.1).property)
      c hc z gen o t ht
  let j := C.incl ∘ e.symm
  have inj : Function.Injective j := C.embedded.2.injective.comp e.symm.injective
  have onto (x) (hx : x ∈ s) : ∃ v, j v = x := by
    obtain ⟨v,_,hv,_⟩ := lifted x hx
    exact ⟨e v,by simp [j,hv]⟩
  have mem (a : Label W p) (v) : v ∈ (D.face a).contacts c ↔ j v ∈ s ∧ label (j v) = a := by
    rw [D.contacts_iff (C := C) upper a c hc e he f ef]
    constructor
    · intro h
      have m : j v ∈ s := by
        obtain ⟨u,w,hu,hw,_⟩ := h
        exact (pts _).mp (mem_iUnion.mpr ⟨a.1,⟨u,hu⟩,⟨w,hw⟩⟩)
      exact ⟨m,unique_label (C := C) (P := P) (a := label (j v)) (b := a)
        hp D.act (lifted _ m) h⟩
    rintro ⟨m,rfl⟩
    exact lifted _ m
  have sums (a : Label W p) : letI := (fin a).fintype
      (∑ v, value a v) = if (l.symm ⟨F,hf⟩,g) = a then 1 else 0 := by
    apply (Incidence.zgen go).1
    exact (spec a).2.symm.trans (eval a)
  obtain ⟨sign,count,hs⟩ := assemble s label (l.symm ⟨F,hf⟩,g) _ fin j inj onto mem value sums
  have localSign (x) (hx : x ∈ s) (v) (hv : C.incl v = x) :
      SignAt (l (label x).1).val T z t (e v) (sign x) := by
    have eq : j (e v) = x := by simp [j,hv]
    let u : (D.face (label x)).contacts c :=
      ⟨e v,(mem _ _).mpr (by rw [eq]; exact ⟨hx,rfl⟩)⟩
    have es : sign x = value (label x) u := (congrArg sign eq.symm).trans (hs _ u)
    rw [es]
    exact (spec _).1 u
  refine ⟨sign,g,t,count,?_,localSign⟩
  intro x hx
  obtain ⟨v,_,hv,_⟩ := lifted x hx
  exact (localSign x hx v hv).unit

end Family

/-- The remaining comparison is local to two parametrized strips and a filling.
In particular the ambient level need not carry a global orientation. -/
def FrameComparison : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R}
    (W : Window J q (r+1)) (N : Model J W.b) {M : GEO12.Manifold}
    (P : Belt.Passage M N.M R.W.X q W.n) (i : Fin W.n)
    (C : Belt.Sphere N.M q) (others : Fin W.m → Belt.Sphere N.M q)
    (F : Sheet R (r+2) q) (T : Sheet R (q+1) (r+1)),
    2 ≤ q → q+3 ≤ d → q+(r+1) = d →
    Marked J W.b F → Marked J W.b T → Regular F T → Represents N (P.belts i) F →
    ∀ e : C.domain ≃ₜ HandleData.Sphere (q+1),
    (∀ v, N.inc (C.incl v) = axis T (e v)) →
    (∀ v, matchesAt (charts C.domain.presentation)
      (ambient Subtype.val) e v) →
    ∀ {x y : N.M} (w : Belt.PairStrips C (P.belts i) x y (Belt.forbidden P i others)),
    Belt.Filled P i others w →
    ∀ (z : H (SpherePair q) q) (t : ℤˣ) (m : ℤ), IsGenerator ℤ z →
    SignAt F T z t (e (w.first.φ (-1,0))) m →
    SignAt F T z t (e (w.first.φ (1,0))) (-m) →
    Whitney.Opposite w.first.sheet w.second.sheet

theorem pair_of_comparison (compare : FrameComparison) : pairType := by
  classical
  intro d q r R J W hn hq hd dim _ _ F hf Y _ _ p hp T mt dis reg ot z az mer
    N M _ P iso upper l hl C hc others u ho
  obtain ⟨f,c,e,pf,ef,he,ce,v,gen,eq⟩ := lift_axis (P := P) hc upper az
  subst z
  have proj (x) : p (c.map x).val = axis T x := by
    obtain ⟨w,rfl⟩ := e.surjective x
    rw [← ef]
    exact (congrFun pf w).trans ((DFunLike.congr_fun upper _).trans (he w))
  have bound : q+3 ≤ N.M.dim := by rw [N.dim]; omega
  obtain ⟨g,label,pg,act,hits⟩ := assign_labels (P := P) (C := C) hp bound f pf (l.symm ⟨F,hf⟩)
  obtain ⟨D,rfl⟩ := Family.build hp upper hl g pg act
  have finite : (Points C P.belts).Finite := by
    have h := finite_hits dim hl hc mt reg
    rw [hits_eq hl hc] at h
    exact Set.Finite.of_finite_image h N.emb.injective.injOn
  let s := finite.toFinset
  have pts (x) : x ∈ Points C P.belts ↔ x ∈ s := finite.mem_toFinset.symm
  have lifted := fun x (hx : x ∈ s) => hits x ((pts x).mpr hx)
  obtain ⟨sign,g,t,count,unit,atSign⟩ := D.signed_counts (C := C) hp upper (by omega)
    (by omega) hf mt reg c proj e he f ef v gen mer s pts label lifted
  apply reduce hn hq hd dim hf mt dis reg ot iso hl hc ho hp f D.g pf D.proj
    s pts label sign lifted unit g count
  intro x hx y hy _ same opp w fill
  have sy := atSign y hy _ w.first.right
  rw [← same,show sign y = -sign x by omega] at sy
  exact compare W N P _ C others _ T hq (by omega) (by omega)
    ((layerMarkings W.low).2 _ (l (label x).1).property) mt
    (reg _ (l (label x).1).property) (hl _) e he ce w fill v t (sign x) gen
    (atSign x hx _ w.first.left) sy

end IndexGeometry.TOP08.LayerPair

namespace IndexGeometry.TOP08.LayerPair.Frames
open Set Filter Topology Module Whitney GEO12
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

lemma join {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (a : Basis ι ℝ X) (b : Basis ι ℝ Y) (U V : X →ₗ[ℝ] Y)
    (nz : (LinearMap.toMatrix a b U).det ≠ 0)
    (sign : Real.sign (LinearMap.toMatrix a b U).det =
      Real.sign (LinearMap.toMatrix a b V).det) :
    ∃ G : ℝ → X →ₗ[ℝ] Y, (∀ t, Function.Bijective (G t)) ∧
      (∀ v, Continuous (fun t => G t v)) ∧ G (-1) = U ∧ G 1 = V := by
  obtain ⟨P,cp,det,l,r⟩ := JointTopology.DFrameBoundary.connect _ _ nz sign
  let s := fun t : ℝ => (t+1)/2
  let G (t : ℝ) := Matrix.toLin a b (P (s t))
  have eval (v : X) (t : ℝ) : G t v = b.equivFun.symm ((P (s t)).mulVec (a.equivFun v)) := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Matrix.repr_toLin a b _ _
  refine ⟨G,fun t => ?_,fun v => ?_,?_,?_⟩
  · let e := (P (s t)).toLinearEquiv'
      (((P (s t)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (det _))).invertible)
    rw [show ⇑(G t) = b.equivFun.symm ∘ e ∘ a.equivFun from funext fun v => eval v t]
    exact b.equivFun.symm.bijective.comp (e.bijective.comp a.equivFun.bijective)
  · simp_rw [eval]
    apply b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ (fun j _ => ((cp i j).continuous.comp
      (show Continuous s by unfold s; fun_prop)).mul continuous_const)
  · unfold G
    rw [show s (-1) = 0 by norm_num [s],l.eq_of_nhds]
    simp
  · unfold G
    rw [show s 1 = 1 by norm_num [s],r.eq_of_nhds]
    simp

variable {M : Manifold} {p q : ℕ} {D : Plane → M}

def boxBasis (p q : ℕ) : Basis (CrossingIdx p q) ℝ (Box p q) :=
  planeBasis.prod (((blockBasis p).prod (blockBasis q)).reindex (Equiv.sumComm _ _))

def combined (T : PlaneTube D p q) (A : Sheet M p) (B : Sheet M q)
    (t : ℝ) : Strip p × Strip q →ₗ[ℝ] Box p q :=
  ((fderiv ℝ (T.e.symm ∘ A.f) (t,0)).toLinearMap.comp (Belt.longitudinal _ t)).coprod
    (fderiv ℝ (T.e.symm ∘ B.f) (t,0)).toLinearMap

def determinant (T : PlaneTube D p q) (A : Sheet M p) (B : Sheet M q) (t : ℝ) :=
  (LinearMap.toMatrix (crossingBasis p q) (boxBasis p q) (combined T A B t)).det

def push (T : PlaneTube D p q) (x : M) : Box p q →ₗ[ℝ] Tangent M x :=
  (mfderiv 𝓘(ℝ,Box p q) M.model T.e (T.e.symm x)).toLinearMap

lemma push_bijective (T : PlaneTube D p q) {x : M} (hx : x ∈ T.e.target) :
    Function.Bijective (push T x) := by
  have h : IsLocalDiffeomorphAt 𝓘(ℝ,Box p q) M.model ∞ T.e (T.e.symm x) :=
    ⟨⟨T.e.toPartialEquiv,T.e.open_source,T.e.open_target,T.forward,T.backward⟩,
      T.e.map_target hx,fun _ _ => rfl⟩
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

lemma push_strip (T : PlaneTube D p q) {r : ℕ} (A : Sheet M r)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hx : A.f (t,0) ∈ T.e.target) (v : Strip r) :
    push T (A.f (t,0)) (fderiv ℝ (T.e.symm ∘ A.f) (t,0) v) =
      mfderiv 𝓘(ℝ,Strip r) M.model A.f (t,0) v := by
  have h := (A.embedded.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht)))
  have k := (T.backward.contMDiffAt (T.e.open_target.mem_nhds hx)).comp (t,0) h
  have comp := mfderiv_comp_apply (g := T.e) (f := T.e.symm ∘ A.f) (t,0)
    ((T.forward.contMDiffAt (T.e.open_source.mem_nhds (T.e.map_target hx))).mdifferentiableAt
      (by simp)) (k.mdifferentiableAt (by simp)) v
  have eq : T.e ∘ T.e.symm ∘ A.f =ᶠ[𝓝 (t,0)] A.f := by
    filter_upwards [h.continuousAt (T.e.open_target.mem_nhds hx)] with z hz using T.e.right_inv hz
  rw [eq.mfderiv_eq,mfderiv_eq_fderiv] at comp
  exact comp.symm


lemma push_continuous (T : PlaneTube D p q) {γ : ℝ → M} {s : Set ℝ}
    (cg : ContinuousOn γ s) (inside : MapsTo γ s T.e.target)
    {v : ℝ → Box p q} (cv : ContinuousOn v s) :
    ContinuousOn (fun t => (⟨γ t,push T (γ t) (v t)⟩ : TangentBundle M.model M)) s := by
  let g := fun t => (⟨T.e.symm (γ t),v t⟩ : TangentBundle 𝓘(ℝ,Box p q) (Box p q))
  have c : ContinuousOn g s :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Box p q)).symm.continuous.comp_continuousOn
      ((T.backward.continuousOn.comp cg inside).prodMk cv)
  have h : ContinuousOn (tangentMap 𝓘(ℝ,Box p q) M.model T.e ∘ g) s := by
    intro t ht
    have ds := T.forward.contMDiffAt (T.e.open_source.mem_nhds (T.e.map_target (inside ht)))
    exact (ds.continuousAt_tangentMap (x₀ := g t) (by simp)).comp_continuousWithinAt (c t ht)
  apply h.congr
  intro t ht
  exact congrArg (fun y => (⟨y,push T (γ t) (v t)⟩ : TangentBundle M.model M))
    (T.e.right_inv (inside ht)).symm

lemma opposite (T : PlaneTube D p q) (A : Sheet M p) (B : Sheet M q)
    (ha : ∀ t ∈ Icc (-1:ℝ) 1, A.f (t,0) ∈ T.e.target)
    (meet : ∀ t ∈ ({-1,1} : Set ℝ), A.f (t,0) = B.f (t,0))
    (nz : determinant T A B (-1) ≠ 0)
    (hs : Real.sign (determinant T A B (-1)) = Real.sign (determinant T A B 1)) :
    Opposite A B := by
  obtain ⟨G,bij,c,l,r⟩ := join (crossingBasis p q) (boxBasis p q)
    (combined T A B (-1)) (combined T A B 1) nz hs
  let γ := fun t => A.f (t,0)
  have cg : ContinuousOn γ (Icc (-1:ℝ) 1) :=
    A.embedded.1.continuousOn.comp (by fun_prop) (fun t ht => A.contains t ht)
  refine ⟨fun t => (push T (γ t)).comp (G t),
    fun t ht => (push_bijective T (ha t ht)).comp (bij t),
    fun v => push_continuous T cg (fun t ht => ha t ht) (c v).continuousOn,?_⟩
  intro t ht
  have eq : G t = combined T A B t := by
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl
    · exact l
    · exact r
  have h : t ∈ Icc (-1:ℝ) 1 := by
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num
  have hb : B.f (t,0) ∈ T.e.target := (meet t ht) ▸ ha t h
  dsimp only [LinearMap.comp_apply]
  rw [eq]
  constructor
  · intro v
    change push T (γ t) (combined T A B t (v,0)) = _
    have ev : combined T A B t (v,0) = fderiv ℝ (T.e.symm ∘ A.f) (t,0) (Belt.longitudinal _ t v) := by
      unfold combined
      rw [LinearMap.coprod_apply]
      simp
    rw [ev]
    exact push_strip T A h (ha t h) (Belt.longitudinal _ t v)
  · intro w
    apply heq_of_eq
    change push T (γ t) (combined T A B t (0,w)) = _
    have ev : combined T A B t (0,w) = fderiv ℝ (T.e.symm ∘ B.f) (t,0) w := by
      unfold combined
      rw [LinearMap.coprod_apply]
      simp
    rw [ev]
    have m : γ t = B.f (t,0) := meet t ht
    rw [m]
    exact push_strip T B h hb w


lemma common_chart {L : Manifold} {Y : Type} [TopologicalSpace Y] {k n m : ℕ}
    {Q : Belt.Passage L M Y k n} {S : Belt.Sphere M k} {O : Fin m → Belt.Sphere M k}
    {i : Fin n} {x y : M}
    {w : Belt.PairStrips S (Q.belts i) x y (Belt.forbidden Q i O)}
    (f : Belt.Filled Q i O w) (hk : 2 ≤ k) (hd : k+3 ≤ M.dim) :
    ∃ (d : Plane → M) (T : PlaneTube d (k-1) (M.dim-k-1)),
      (∀ t ∈ Icc (-1:ℝ) 1, w.first.sheet.f (t,0) ∈ T.e.target ∧
        w.second.sheet.f (t,0) ∈ T.e.target) ∧
      ∀ t ∈ ({-1,1} : Set ℝ), w.first.sheet.f (t,0) = w.second.sheet.f (t,0) := by
  have cl : f.C ⊆ lens := f.cover ▸ subset_union_left
  have kl : f.K ⊆ lens := f.cover ▸ subset_union_right
  obtain ⟨d,patch,inside,fix,_⟩ := Belt.embed_lens (by omega : 5 ≤ M.dim) hd
    (fun _ : Fin 1 => S) f.continuous f.inside f.cc cl f.ck kl f.opened f.contains
    f.smooth f.inj f.immersion (Belt.union_closed Q.belts) f.miss
  have dims : M.dim = (k-1)+(M.dim-k-1)+2 := by omega
  obtain ⟨T⟩ := DiskChart.tube_of_charts patch (fun x hx =>
    diskChart_of_extension dims patch hx (inside (mem_image_of_mem d hx)))
  have within (x) (hx : x ∈ lens) : d x ∈ T.e.target :=
    T.disk x hx ▸ T.e.map_source (T.inside x hx)
  refine ⟨d,T,?_,?_⟩
  · intro t ht
    obtain ⟨ha,hc⟩ := f.first.near t ht
    obtain ⟨hb,he⟩ := f.second.near t ht
    rw [← (f.first.trace t ht).1,← (f.second.trace t ht).1,
      ← fix (mem_of_mem_nhdsWithin ha hc),← fix (mem_of_mem_nhdsWithin hb he)]
    exact ⟨within _ ha,within _ hb⟩
  intro t ht
  have h : t ∈ Icc (-1:ℝ) 1 := by
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num
  rw [← (f.first.trace t h).1,← (f.second.trace t h).1]
  rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num [arc,height]


open JointTopology HandleData SideMorse TestSphere LayerRows LayerPosition
open DiskCopies DiskSpec P202Specs.LocalOrientation

/-- Both determinants use a single chart on the Whitney disk. The first block
already includes the longitudinal reversal at the right endpoint. -/
def CornerSigns : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}
    (N : Model J b) (C : Belt.Sphere N.M q) (B : Belt.Sphere N.M (N.M.dim-q))
    (F : TestSphere.Sheet R (r+2) q) (T : TestSphere.Sheet R (q+1) (r+1)),
    2 ≤ q → q+3 ≤ d → q+(r+1) = d →
    Marked J b F → Marked J b T → Regular F T → Represents N B F →
    ∀ e : C.domain ≃ₜ HandleData.Sphere (q+1),
    (∀ v, N.inc (C.incl v) = axis T (e v)) →
    (∀ v, matchesAt (charts C.domain.presentation) (ambient Subtype.val) e v) →
    ∀ {x y : N.M} {bad : Set N.M} (w : Belt.PairStrips C B x y bad)
      {dsk : Whitney.Plane → N.M} (U : PlaneTube dsk (q-1) (N.M.dim-q-1)),
    (∀ t ∈ Icc (-1:ℝ) 1, w.first.sheet.f (t,0) ∈ U.e.target ∧
      w.second.sheet.f (t,0) ∈ U.e.target) →
    ∀ (z : H (SpherePair q) q) (t : ℤˣ) (m : ℤ), IsGenerator ℤ z →
    SignAt F T z t (e (w.first.φ (-1,0))) m →
    SignAt F T z t (e (w.first.φ (1,0))) (-m) →
    let δ := determinant U w.first.sheet w.second.sheet
    δ (-1) ≠ 0 ∧ Real.sign (δ (-1)) = Real.sign (δ 1)

theorem comparison_of_corner_signs (h : CornerSigns) : FrameComparison := by
  intro d q r R J W N M P i C others F T hq hd dim hf ht reg rep e he ce x y w fill z t m gen sx sy
  obtain ⟨dsk,U,inside,meet⟩ := common_chart fill hq (by rw [N.dim]; omega)
  obtain ⟨nz,sign⟩ := h N C (P.belts i) F T hq hd dim hf ht reg rep e he ce
    w U inside z t m gen sx sy
  exact opposite U _ _ (fun a ha => (inside a ha).1) meet nz sign

theorem pair_of_corner_signs (h : CornerSigns) : pairType :=
  pair_of_comparison (comparison_of_corner_signs h)

end IndexGeometry.TOP08.LayerPair.Frames

namespace IndexGeometry.TOP08.LayerPair.Arc
open Set Filter Topology CategoryTheory JointTopology DiskCopies DiskSpec
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation LocalDegree ChartSignSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {q : ℕ}

/-- Excise to one chart along the entire path, then translate its origin.
This compares signs without a choice of orientation on the chart target. -/
structure Data (V X : Type) [TopologicalSpace V] [TopologicalSpace X] where
  e : OpenPartialHomeomorph V X
  path : C(unitInterval,V)
  inside : ∀ t, path t ∈ e.source

namespace Data
variable (a : Data V X)

def locus : Set X := range (a.e ∘ a.path)
def patch : Pair.{0} := ⟨TopCat.of a.e.source,{x | x.val ∉ range a.path}⟩
def coord : a.patch ⟶ supportedPair X a.locus :=
  ⟨TopCat.ofHom ⟨fun w => a.e w.val,a.e.continuousOn.comp_continuous continuous_subtype_val
    (fun w => w.property)⟩,by
    intro w hw
    rintro ⟨t,ht⟩
    exact hw ⟨t,a.e.injOn (a.inside t) w.property ht⟩⟩

lemma emb : IsEmbedding a.coord.map :=
  a.e.isEmbedding_restrict

lemma iso [T2Space X] : IsIso (pushH q a.coord) := by
  have cl : IsClosed a.locus := (isCompact_range
    (a.e.continuousOn.comp_continuous a.path.continuous a.inside)).isClosed
  have eq : a.coord.map '' univ = a.e.target := by
    rw [image_univ]
    exact Subset.antisymm (by rintro _ ⟨v,rfl⟩; exact a.e.map_source v.property)
      (fun x hx => ⟨⟨_,a.e.map_target hx⟩,a.e.right_inv hx⟩)
  apply Cocore.neighborhoodIso _ a.emb _
    ((isCompact_range a.path.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)
    cl.isOpen_compl univ isOpen_univ
  · rw [eq]; exact a.e.open_target
  · rw [eq]
    rintro x hx ⟨t,rfl⟩
    exact hx (a.e.map_source (a.inside t))
  exact fun w => ⟨fun h ⟨t,ht⟩ => h ⟨t,congrArg a.e ht⟩,fun h => a.coord.mapsTo h⟩

def shift (i : V ≃L[ℝ] E q) (t : unitInterval) : a.patch ⟶ punctured q :=
  ⟨TopCat.ofHom ⟨fun w => i (w.val - a.path t),
    i.continuous.comp (continuous_subtype_val.sub continuous_const)⟩,by
    intro w hw e
    exact hw ⟨t,(sub_eq_zero.mp (i.injective (e.trans i.map_zero.symm))).symm⟩⟩

lemma shift_same (i : V ≃L[ℝ] E q) :
    pushH q (a.shift i 0) = pushH q (a.shift i 1) := by
  let motion : P202Specs.PrismHomotopy.PairHomotopy (a.shift i 0) (a.shift i 1) :=
    ⟨⟨⟨fun z => i (z.2.val - a.path z.1),i.continuous.comp
      (continuous_snd.subtype_val.sub (a.path.continuous.comp continuous_fst))⟩,
      fun _ => rfl,fun _ => rfl⟩,fun t w => (a.shift i t).mapsTo w.property⟩
  exact (Singular.relativeHomology_conditional ℤ ℤ motion q).1

def loc (t : unitInterval) : supportedPair X a.locus ⟶ localPair X (a.e (a.path t)) :=
  pointMap (show a.e (a.path t) ∈ a.locus from ⟨t,rfl⟩)

def change (i : V ≃L[ℝ] E q) (t : unitInterval) (x : X) := i (a.e.symm x - a.path t)

lemma evaluate [T2Space X] (i : V ≃L[ℝ] E q) (t : unitInterval)
    (c : Chart q (a.e (a.path t))) (L : E q ≃L[ℝ] E q)
    (germ : Germ (a.change i t ∘ c.e) L)
    (z : H a.patch q) (o : H (punctured q) q) (s u : ℤˣ)
    (hs : Signed ℤ c s (pushH q (a.coord ≫ a.loc t) z))
    (hu : Signed ℤ (BeltCount.standard q) u o) :
    pushH q (a.shift i t) z = (s.val * u.val * LinearSignSpec.sign L) • o := by
  let B : Pair.{0} := ⟨a.patch.space,{w | w.val ≠ a.path t}⟩
  let j : a.patch ⟶ B := ⟨𝟙 _,fun w hw h => hw ⟨t,h.symm⟩⟩
  let b : B ⟶ localPair X (a.e (a.path t)) :=
    ⟨a.coord.map,fun w hw h => hw (a.e.injOn w.property (a.inside t) h)⟩
  let k : B ⟶ punctured q :=
    ⟨(a.shift i t).map,fun w hw e => hw (sub_eq_zero.mp (i.injective (e.trans i.map_zero.symm)))⟩
  have invs : IsIso (pushH q b) := by
    have eq : b.map '' univ = a.e.target := by
      rw [image_univ]
      exact Subset.antisymm (by rintro _ ⟨v,rfl⟩; exact a.e.map_source v.property)
        (fun x hx => ⟨⟨_,a.e.map_target hx⟩,a.e.right_inv hx⟩)
    apply Cocore.neighborhoodIso b a.emb (fun w =>
      ⟨fun h e => h (congrArg a.e e),fun h => b.mapsTo h⟩)
      (isOpen_ne_fun continuous_subtype_val continuous_const)
      (isOpen_ne_fun continuous_id continuous_const) univ isOpen_univ
    · rw [eq]; exact a.e.open_target
    rw [eq]
    exact fun x hx e => hx (e.symm ▸ a.e.map_source (a.inside t))
  have h0 : a.change i t (a.e (a.path t)) = 0 := by
    simp [change,a.e.left_inv (a.inside t)]
  have hc : ContinuousAt (a.change i t) (a.e (a.path t)) :=
    i.continuous.continuousAt.comp
      ((a.e.symm.continuousAt (a.e.map_source (a.inside t))).sub continuousAt_const)
  have near : ∀ᶠ w in 𝓝 (0 : E q), c.e w ∈ a.e.target :=
    (c.e.continuousAt c.mem) (a.e.open_target.mem_nhds (by rw [c.center]; exact a.e.map_source (a.inside t)))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem (c.e.open_source.mem_nhds c.mem) near)
  let A : Patch (E q) := ⟨U,op,mem⟩
  have hA : A.carrier ⊆ c.e.source := fun _ h => (sub h).1
  have hU (w : A.cut.excised.space) : c.e w.val ∈ a.e.target :=
    (sub (not_not.mp w.property)).2
  let m : A.cut.excised ⟶ B :=
    ⟨TopCat.ofHom ⟨fun w => ⟨a.e.symm (c.e w.val),a.e.map_target (hU w)⟩,
      (a.e.continuousOn_symm.comp_continuous (c.param A hA).map.hom.continuous hU).subtype_mk _⟩,
      fun w hw e => (c.param A hA).mapsTo hw ((a.e.right_inv (hU w)).symm.trans (congrArg a.e e))⟩
  have square : m ≫ b = c.param A hA :=
    PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun w => a.e.right_inv (hU w))
  obtain ⟨iso,R,⟨eq,deg⟩,_⟩ := (localDegree ℤ q X (E q) _ _ c (BeltCount.standard q)
    (a.change i t) h0 hc L germ).2 A hA (m ≫ k) (fun _ => rfl)
  let Hq := relativeHomologyFunctor ℤ ℤ (q : ℤ)
  have mi : IsIso (Hq.map m) := by
    have : IsIso (Hq.map m ≫ Hq.map b) := by rw [← Hq.map_comp,square]; exact iso
    exact IsIso.of_isIso_comp_right (Hq.map m) (Hq.map b)
  have rel : Hq.map b ≫ R = Hq.map k := by
    rw [← cancel_epi (Hq.map m),← Category.assoc,← Hq.map_comp,square,eq,Hq.map_comp]
  have val := (deg s u _ _ hs hu).1
  change R (Hq.map (j ≫ b) z) = _ at val
  rw [Hq.map_comp,← ModuleCat.comp_apply,Category.assoc,rel,← Hq.map_comp] at val
  exact val


/-- The homological sign of a global generator in the strip coordinates
agrees at the two ends. No orientation of the ambient space occurs. -/
lemma transport [T2Space X] (i : V ≃L[ℝ] E q)
    (c₀ : Chart q (a.e (a.path 0))) (c₁ : Chart q (a.e (a.path 1)))
    (L₀ L₁ : E q ≃L[ℝ] E q)
    (g₀ : Germ (a.change i 0 ∘ c₀.e) L₀) (g₁ : Germ (a.change i 1 ∘ c₁.e) L₁)
    (z : H (supportedPair X a.locus) q) (s₀ s₁ : ℤˣ)
    (h₀ : Signed ℤ c₀ s₀ (pushH q (a.loc 0) z))
    (h₁ : Signed ℤ c₁ s₁ (pushH q (a.loc 1) z)) :
    s₀.val * LinearSignSpec.sign L₀ = s₁.val * LinearSignSpec.sign L₁ := by
  obtain ⟨o,⟨ho,gen⟩,_⟩ := LocalDegree.generator ℤ q (E q) 0 (BeltCount.standard q) 1
  letI := a.iso (q := q)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (pushH q a.coord)).mp (by infer_instance) z
  have eq (t) : pushH q (a.coord ≫ a.loc t) w = pushH q (a.loc t) z := by
    unfold pushH
    rw [Functor.map_comp,ModuleCat.comp_apply]
    exact congrArg _ hw
  have left := a.evaluate i 0 c₀ L₀ g₀ w o s₀ 1 (by rw [eq]; exact h₀) ho
  have right := a.evaluate i 1 c₁ L₁ g₁ w o s₁ 1 (by rw [eq]; exact h₁) ho
  rw [a.shift_same i,Units.val_one,mul_one] at left
  rw [Units.val_one,mul_one] at right
  exact (Incidence.zgen gen).1 (left.symm.trans right)

end Data
end IndexGeometry.TOP08.LayerPair.Arc

namespace IndexGeometry.TOP08.LayerPair.Frames
open JointTopology HandleData LayerPosition SideMorse Set Filter Topology
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {d i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}
    {N : Model J b} {T : TestSphere.Sheet R (i+1) j}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma transition (A : AxisModel N T) (φ : Belt.Param A.domain Z)
    {w : Z} (hw : w ∈ φ.source) {c : Crossing.Coordinates i}
    (hc : Crossing.Chart c) (center : c.symm 0 = A.param (φ w)) :
    let f := φ.symm ∘ A.patch c
    f 0 = w ∧ ContDiffAt ℝ ∞ f 0 ∧ Function.Bijective (fderiv ℝ f 0) := by
  intro f
  have eq : A.patch c 0 = φ w := A.param.symm_apply_eq.mpr center
  have h : A.patch c 0 ∈ φ.target := eq.symm ▸ φ.map_source hw
  obtain ⟨da,ba,_⟩ := (A.patchLocal hc).full (by simp [A.dim,V])
  have dp := φ.symm.contMDiffOn_toFun.contMDiffAt (φ.open_target.mem_nhds h)
  have bp := ((φ.symm.isLocalDiffeomorphAt _ _ _ h).mfderivToContinuousLinearEquiv
    (by simp)).bijective
  refine ⟨(congrArg φ.symm eq).trans (φ.left_inv hw),
    contMDiffAt_iff_contDiffAt.mp (dp.comp 0 da),?_⟩
  have comp := mfderiv_comp 0 (dp.mdifferentiableAt (by simp)) (da.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at comp
  have hbij := bp.comp ba
  change Function.Bijective (⇑((mfderiv A.domain.model 𝓘(ℝ,Z) φ.symm (A.patch c 0)).comp (mfderiv 𝓘(ℝ,V i) A.domain.model (A.patch c) 0))) at hbij
  rw [← comp] at hbij
  exact hbij

lemma linear_germ (f : V i → Z) (w : Z) (h0 : f 0 = w)
    (sm : ContDiffAt ℝ ∞ f 0) (bij : Function.Bijective (fderiv ℝ f 0))
    (e : Z ≃L[ℝ] V i) :
    ∃ L : V i ≃L[ℝ] V i, ChartSignSpec.Germ (fun x => e (f x - w)) L ∧
      ∀ v, L v = e (fderiv ℝ f 0 v) := by
  let L := e.toContinuousLinearMap.comp (fderiv ℝ f 0)
  have b : Function.Bijective L := e.bijective.comp bij
  let u := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr b.1)
    (LinearMap.range_eq_top.mpr b.2)
  have df := (sm.differentiableAt (by simp)).hasFDerivAt.sub_const w
  exact ⟨u,⟨by simp [h0],(e.contDiff.contDiffAt.comp _ (sm.sub contDiffAt_const)).of_le
    (by simp),e.toContinuousLinearMap.hasFDerivAt.comp 0 df⟩,fun _ => rfl⟩


open CategoryTheory DiskCopies P202Specs.LocalOrientation
variable {q r : ℕ} {F : TestSphere.Sheet R (r+2) q}
  {U : TestSphere.Sheet R (q+1) (r+1)}

/-- Use the same linear coordinates on the source strip at both crossings. -/
def StripSign (F : TestSphere.Sheet R (r+2) q) (U : TestSphere.Sheet R (q+1) (r+1))
    (A : AxisModel N U) (φ : Belt.Param A.domain Z) (e : Z ≃L[ℝ] V q)
    (w : Z) (s : ℤ) : Prop :=
  ∃ (c : LocalDegree.Chart q (A.param (φ w))) (L H : V q ≃L[ℝ] V q),
    Crossing.Chart c.e.symm ∧ ChartSignSpec.Germ (coordinate F U ∘ c.e) L ∧
    (∀ v, H v = e (fderiv ℝ (φ.symm ∘ A.param.symm ∘ c.e) 0 v)) ∧
    s = LinearSignSpec.sign L * LinearSignSpec.sign H

def arcData (A : AxisModel N U) (φ : Belt.Param A.domain Z)
    (p : C(unitInterval,Z)) (hp : ∀ t, p t ∈ φ.source) :
    Arc.Data Z (HandleData.Sphere (q+1)) where
  e := φ.toOpenPartialHomeomorph.trans A.param.toOpenPartialHomeomorph
  path := p
  inside := fun t => ⟨hp t,mem_univ _⟩

lemma strip_signs (A : AxisModel N U) (φ : Belt.Param A.domain Z)
    (e : Z ≃L[ℝ] V q) (p : C(unitInterval,Z)) (hp : ∀ t, p t ∈ φ.source)
    {x y : Z} (ex : p 0 = x) (ey : p 1 = y)
    {z : H (LayerRows.SpherePair q) q} {t : ℤˣ} {m : ℤ}
    (left : SignAt F U z t (A.param (φ x)) m)
    (right : SignAt F U z t (A.param (φ y)) (-m)) :
    ∃ s, StripSign F U A φ e x s ∧ StripSign F U A φ e y (-s) := by
  subst x y
  let a := arcData A φ p hp
  obtain ⟨c,s,L,hc,sc,gl,ml⟩ := left
  obtain ⟨d,u,K,hd,sd,gk,mk⟩ := right
  obtain ⟨h0,sm,bj⟩ := transition A φ (hp 0) hc c.center
  obtain ⟨h1,sm',bj'⟩ := transition A φ (hp 1) hd d.center
  obtain ⟨H,gh,eh⟩ := linear_germ _ _ h0 sm bj e
  obtain ⟨G,gg,eg⟩ := linear_germ _ _ h1 sm' bj' e
  let i : LayerRows.SpherePair q ⟶ supportedPair (HandleData.Sphere (q+1)) a.locus :=
    ⟨𝟙 _,fun _ h => False.elim h⟩
  have sx : LocalDegree.Signed ℤ c s (pushH q (a.loc 0) (pushH q i z)) := by
    rw [← ModuleCat.comp_apply]
    unfold pushH
    rw [← Functor.map_comp]
    exact sc
  have sy : LocalDegree.Signed ℤ d u (pushH q (a.loc 1) (pushH q i z)) := by
    rw [← ModuleCat.comp_apply]
    unfold pushH
    rw [← Functor.map_comp]
    exact sd
  have tr := a.transport e c d H G gh gg (pushH q i z) s u sx sy
  refine ⟨_,⟨c,L,H,hc,gl,eh,rfl⟩,d,K,G,hd,gk,eg,?_⟩
  have st : s.val * t.val ≠ 0 := mul_ne_zero s.ne_zero t.ne_zero
  apply mul_left_cancel₀ st
  calc
    _ = -(m * LinearSignSpec.sign H) := by rw [ml]; ring
    _ = u.val * t.val * LinearSignSpec.sign K * LinearSignSpec.sign H := by rw [← mk,neg_mul]
    _ = s.val * t.val * (LinearSignSpec.sign K * LinearSignSpec.sign G) := by
      have hunit : s.val * s.val = u.val * u.val := by
        rcases Int.units_eq_one_or s with rfl|rfl <;>
          rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num
      have h : u.val * LinearSignSpec.sign H = s.val * LinearSignSpec.sign G := by
        apply mul_left_cancel₀ s.ne_zero
        linear_combination u.val * tr - LinearSignSpec.sign G * hunit
      linear_combination t.val * LinearSignSpec.sign K * h


open Module Whitney

lemma triangular {X Y I J : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : Basis I ℝ X) (b : Basis J ℝ Y) (L : X × Y →ₗ[ℝ] X × Y)
    (P : X →ₗ[ℝ] X) (left : ∀ x, (L (x,0)).1 = P x)
    (right : ∀ y, L (0,y) = (0,y)) :
    L.det = P.det := by
  let C := LinearMap.toMatrix (a.prod b) (a.prod b) L
  let R : Matrix J I ℝ := fun i j => C (.inr i) (.inl j)
  have eq : C = Matrix.fromBlocks (LinearMap.toMatrix a a P) 0 R 1 := by
    ext (i|i) (j|j)
    · simp [C,LinearMap.toMatrix_apply,Basis.prod_apply,left,Basis.prod_repr_inl]
    · simp [C,LinearMap.toMatrix_apply,Basis.prod_apply,right]
    · rfl
    · simp [C,LinearMap.toMatrix_apply,Basis.prod_apply,right,Matrix.one_apply,
        Finsupp.single_apply,eq_comm]
  unfold C at eq
  rw [← LinearMap.det_toMatrix (a.prod b),eq,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,
    mul_one,LinearMap.det_toMatrix]

lemma det_longitudinal (k : ℕ) (t : ℝ) : (Belt.longitudinal k t).det = -t := by
  unfold Belt.longitudinal
  rw [LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,
      finrank_self,pow_one,mul_one,mul_one]

lemma det_ratio {k : ℕ} (e : Strip k ≃L[ℝ] V q) (H L : V q ≃L[ℝ] V q)
    (P : Strip k →ₗ[ℝ] Strip k) (eq : ∀ v, P (e.symm (H v)) = e.symm (L v)) :
    P.det * (LinearEquiv.det H.toLinearEquiv).val = (LinearEquiv.det L.toLinearEquiv).val := by
  let B := e.toLinearEquiv
  have comp : (B.toLinearMap.comp (P.comp B.symm.toLinearMap)).comp H.toLinearEquiv.toLinearMap =
      L.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e (P (e.symm (H x))) = L x
    rw [eq,e.apply_symm_apply]
  rw [← LinearMap.det_conj P B]
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  rw [← LinearMap.det_comp,comp]


lemma sign_mul (x y : ℝ) : Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with a|rfl|a
  · rcases lt_trichotomy y 0 with b|rfl|b
    · rw [Real.sign_of_neg a,Real.sign_of_neg b,Real.sign_of_pos (mul_pos_of_neg_of_neg a b)]
      norm_num
    · simp
    · rw [Real.sign_of_neg a,Real.sign_of_pos b,Real.sign_of_neg (mul_neg_of_neg_of_pos a b),mul_one]
  · simp
  rcases lt_trichotomy y 0 with b|rfl|b
  · rw [Real.sign_of_pos a,Real.sign_of_neg b,Real.sign_of_neg (mul_neg_of_pos_of_neg a b),one_mul]
  · simp
  · rw [Real.sign_of_pos a,Real.sign_of_pos b,Real.sign_of_pos (mul_pos a b),one_mul]

lemma cast_sign (L : V q ≃L[ℝ] V q) :
    (LinearSignSpec.sign L : ℝ) = Real.sign (LinearEquiv.det L.toLinearEquiv).val := by
  unfold LinearSignSpec.sign
  rcases (LinearEquiv.det L.toLinearEquiv).ne_zero.lt_or_gt with h|h
  · rw [if_neg (not_lt.mpr h.le),Real.sign_of_neg h]; simp
  · rw [if_pos h,Real.sign_of_pos h]; simp

lemma sign_ratio {k : ℕ} (e : Strip k ≃L[ℝ] V q) (H L : V q ≃L[ℝ] V q)
    (P : Strip k →ₗ[ℝ] Strip k) (eq : ∀ v, P (e.symm (H v)) = e.symm (L v)) :
    Real.sign P.det = ((LinearSignSpec.sign L * LinearSignSpec.sign H : ℤ) : ℝ) := by
  have a := congrArg Real.sign (det_ratio e H L P eq)
  rw [sign_mul] at a
  rw [Int.cast_mul,cast_sign,cast_sign,← a,mul_assoc]
  rcases (LinearEquiv.det H.toLinearEquiv).ne_zero.lt_or_gt with h|h
  · rw [Real.sign_of_neg h]; ring
  · rw [Real.sign_of_pos h]; ring

variable {M : GEO12.Manifold} {D : Whitney.Plane → M} {k n : ℕ}

abbrev Reader (k n : ℕ) := Box k n →ₗ[ℝ] Strip k × Strip n

def jac (G : Reader k n) :=
  (LinearMap.toMatrix (boxBasis k n) (crossingBasis k n) G).det

lemma jac_ne (G : Reader k n) (h : Function.Bijective G) : jac G ≠ 0 :=
  ((LinearEquiv.ofBijective G h).isUnit_det (boxBasis k n) (crossingBasis k n)).ne_zero

lemma jac_sign (G : ℝ → Reader k n)
    (c : ∀ v, ContinuousOn (fun t => G t v) (Icc (-1:ℝ) 1))
    (b : ∀ t ∈ Icc (-1:ℝ) 1, Function.Bijective (G t)) :
    Real.sign (jac (G (-1))) = Real.sign (jac (G 1)) := by
  have cj : ContinuousOn (fun t => jac (G t)) (Icc (-1:ℝ) 1) := by
    have h := (DFrameBoundary.det_continuous (crossingBasis k n)).comp_continuousOn
      (show ContinuousOn (fun t i => G t (boxBasis k n i)) (Icc (-1:ℝ) 1) from
        continuousOn_pi.mpr (fun i => c _))
    simpa only [jac,Basis.det_apply,LinearMap.toMatrix_eq_basisToMatrix,Function.comp_def] using h
  have sub : MapsTo (fun t : ℝ => 2*t-1) (Icc 0 1) (Icc (-1) 1) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have eq := DFrameBoundary.sign_const (cj.comp (by fun_prop) sub)
    (fun t ht => jac_ne _ (b _ (sub ht)))
  norm_num [Function.comp_apply] at eq
  exact eq

def projected (U : PlaneTube D k n) (A : Whitney.Sheet M k) (G : Reader k n) (t : ℝ) :
    Strip k →ₗ[ℝ] Strip k :=
  (LinearMap.fst ℝ _ _).comp (G.comp (fderiv ℝ (U.e.symm ∘ A.f) (t,0)).toLinearMap)

lemma corner_product (U : PlaneTube D k n) (A : Whitney.Sheet M k) (B : Whitney.Sheet M n)
    (G : Reader k n) (t : ℝ)
    (right : ∀ w, G (fderiv ℝ (U.e.symm ∘ B.f) (t,0) w) = (0,w)) :
    jac G * determinant U A B t = (projected U A G t).det * (-t) := by
  have eq : (G.comp (combined U A B t)).det =
      ((projected U A G t).comp (Belt.longitudinal k t)).det := by
    apply triangular ((Basis.singleton Unit ℝ).prod (blockBasis k))
      ((Basis.singleton Unit ℝ).prod (blockBasis n))
    · intro v
      simp only [combined,LinearMap.comp_apply,LinearMap.coprod_apply,map_zero,add_zero]
      rfl
    intro w
    simp only [combined,LinearMap.comp_apply,LinearMap.coprod_apply,map_zero,zero_add]
    exact right w
  rw [← LinearMap.det_toMatrix (crossingBasis k n),LinearMap.toMatrix_comp _
    (boxBasis k n),Matrix.det_mul,LinearMap.det_comp,det_longitudinal] at eq
  exact eq


set_option synthInstance.maxHeartbeats 160000
section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

lemma undo {f : X → Y} {g : Y → Z} (hf : ContDiffAt ℝ ∞ f 0)
    (bf : Function.Bijective (fderiv ℝ f 0)) (hc : ContDiffAt ℝ ∞ (g ∘ f) 0)
    (bc : Function.Bijective (fderiv ℝ (g ∘ f) 0)) :
    ContDiffAt ℝ ∞ g (f 0) ∧ Function.Bijective (fderiv ℝ g (f 0)) := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f 0)
    (LinearMap.ker_eq_bot.mpr bf.1) (LinearMap.range_eq_top.mpr bf.2)
  have df : HasFDerivAt f L.toContinuousLinearMap 0 :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have dg : ContDiffAt ℝ ∞ g (f 0) := by
    let k := hf.localInverse df nz
    have h : ContDiffAt ℝ ∞ (g ∘ f) (k (f 0)) := by
      rw [show k (f 0) = 0 from hf.localInverse_apply_image df nz]
      exact hc
    apply (h.comp (f 0) (hf.to_localInverse df nz)).congr_of_eventuallyEq
    filter_upwards [(hf.hasStrictFDerivAt' df nz).eventually_right_inverse]
      with y hy using congrArg g hy.symm
  rw [fderiv_comp 0 (dg.differentiableAt (by simp)) (hf.differentiableAt (by simp))] at bc
  exact ⟨dg,(Function.Bijective.of_comp_iff _ bf).mp bc⟩
end

open Surgery.CrossingProof TestSphere
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

variable {dsk : Whitney.Plane → N.M}

open scoped Classical in
def inverseWall (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (y : Box k n) : Strip k × Strip n :=
  if h : ∃ w, F w = N.inc (P.e y) then
    (e.symm h.choose.2.val,φ.symm (B.param.symm h.choose.1)) else 0

lemma inverseWall_eq (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (hf : Marked J b F) {y : Box k n} {w} (h : F w = N.inc (P.e y)) :
    inverseWall B φ e P y = (e.symm w.2.val,φ.symm (B.param.symm w.1)) := by
  have ex : ∃ w, F w = N.inc (P.e y) := ⟨w,h⟩
  unfold inverseWall
  rw [dif_pos ex,hf.1.injective (ex.choose_spec.trans h.symm)]

lemma regular_wall (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (hf : Marked J b F) (dim : q+(r+1) = d) {w : Strip n} (hw : w ∈ φ.source)
    (inside : B.incl (φ w) ∈ P.e.target) :
    let y := P.e.symm (B.incl (φ w))
    ContDiffAt ℝ ∞ (inverseWall B φ e P) y ∧
      Function.Bijective (fderiv ℝ (inverseWall B φ e P) y) := by
  obtain ⟨c,hc,ec⟩ := JointTopology.Surgery.centered (B.param (φ w))
  let f := φ.symm ∘ B.patch c
  obtain ⟨_,df,bf⟩ := transition B φ hw hc ec
  let g := lift N hf ∘ (param c : V (r+1) × V q → _)
  have h0 : g 0 = B.incl (φ w) := by
    apply N.emb.injective
    rw [B.center]
    change N.inc (lift N hf (c.symm 0,Crossing.disk 0)) = _
    rw [lift_eq,ec]; rfl
  have hm : g 0 ∈ P.e.target := h0.symm ▸ inside
  obtain ⟨dg,bg,_⟩ := (wallLocal N hf hc).full
    (by simp [Module.finrank_prod,V,N.dim,add_comm,dim])
  let a := P.e.symm ∘ g
  have dp := P.backward.contMDiffAt (P.e.open_target.mem_nhds hm)
  have lp : IsLocalDiffeomorphAt N.M.model 𝓘(ℝ,Box k n) ∞ P.e.symm (g 0) :=
    ⟨⟨P.e.symm.toPartialEquiv,P.e.open_target,P.e.open_source,P.backward,P.forward⟩,
      hm,fun _ _ => rfl⟩
  have da : ContDiffAt ℝ ∞ a 0 := contMDiffAt_iff_contDiffAt.mp (dp.comp 0 dg)
  have ba : Function.Bijective (fderiv ℝ a 0) := by
    have bij : Function.Bijective (mfderiv 𝓘(ℝ,V (r+1) × V q) 𝓘(ℝ,Box k n) a 0) := by
      unfold a
      rw [mfderiv_comp _ (dp.mdifferentiableAt (by simp)) (dg.mdifferentiableAt (by simp))]
      exact (lp.mfderivToContinuousLinearEquiv (by simp)).bijective.comp bg
    rw [mfderiv_eq_fderiv] at bij
    exact bij
  let h : V (r+1) × V q → Strip k × Strip n := fun z => (e.symm z.2,f z.1)
  have eq : inverseWall B φ e P ∘ a =ᶠ[𝓝 0] h := by
    filter_upwards [dg.continuousAt (P.e.open_target.mem_nhds hm),param_read (q := q) hc]
      with z hz hz'
    have hit : F (param c z) = N.inc (P.e (a z)) := by
      rw [show P.e (a z) = g z from P.e.right_inv hz]
      exact (lift_eq hf _).symm
    exact (inverseWall_eq B φ e P hf hit).trans
      (Prod.ext (congrArg e.symm (congrArg Prod.snd hz')) rfl)
  have dh : ContDiffAt ℝ ∞ h 0 :=
    (e.symm.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk
      ((show ContDiffAt ℝ ∞ f (0 : V (r+1) × V q).1 from df).comp _ contDiffAt_fst)
  have bh : Function.Bijective (fderiv ℝ h 0) := by
    have hh := (e.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : V (r+1) × V q)
      hasFDerivAt_snd).prodMk
      ((show HasFDerivAt f (fderiv ℝ f 0) (0 : V (r+1) × V q).1 from
        (df.differentiableAt (by simp)).hasFDerivAt).comp _ hasFDerivAt_fst)
    rw [show fderiv ℝ h 0 = _ from hh.fderiv]
    exact (e.symm.bijective.prodMap bf).comp (Equiv.prodComm _ _).bijective
  have ans := undo da ba (dh.congr_of_eventuallyEq eq) (by rw [eq.fderiv_eq]; exact bh)
  rwa [show a 0 = P.e.symm (B.incl (φ w)) from congrArg P.e.symm h0] at ans

def reader (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n) (t : ℝ) : Reader k n :=
  (fderiv ℝ (inverseWall B φ e P) (P.e.symm (B.incl (φ (t,0))))).toLinearMap

lemma reader_right (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (hf : Marked J b F) (dim : q+(r+1) = d) {t : ℝ} (hw : (t,0) ∈ φ.source)
    (inside : B.incl (φ (t,0)) ∈ P.e.target)
    (a : Whitney.Sheet N.M n) (ha : a.f = B.incl ∘ φ) (ht : t ∈ Icc (-1:ℝ) 1) :
    ∀ v, reader B φ e P t (fderiv ℝ (P.e.symm ∘ a.f) (t,0) v) = (0,v) := by
  have h := a.embedded.1.contMDiffAt (a.opened.mem_nhds (a.contains t ht))
  rw [ha] at h ⊢
  have df := contMDiffAt_iff_contDiffAt.mp
    ((P.backward.contMDiffAt (P.e.open_target.mem_nhds inside)).comp (t,0) h)
  have eq : inverseWall B φ e P ∘ P.e.symm ∘ B.incl ∘ φ =ᶠ[𝓝 (t,0)]
      (ContinuousLinearMap.inr ℝ (Strip k) (Strip n)) := by
    filter_upwards [φ.open_source.mem_nhds hw,h.continuousAt (P.e.open_target.mem_nhds inside)]
      with w hw' hy
    have hit : F (B.param (φ w), Crossing.disk 0) = N.inc (P.e (P.e.symm (B.incl (φ w)))) := by
      change B.incl (φ w) ∈ P.e.target at hy
      rw [P.e.right_inv hy,B.center]; rfl
    simp only [Function.comp_apply,inverseWall_eq B φ e P hf hit,disk_zero,map_zero,
      Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (φ.left_inv hw')
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := P.e.symm ∘ B.incl ∘ φ) (g := inverseWall B φ e P) (t,0) ((regular_wall B φ e P hf dim hw inside).1.differentiableAt (by simp))
    (df.differentiableAt (by simp)),ContinuousLinearMap.fderiv] at de
  exact fun v => DFunLike.congr_fun de v


lemma reader_left (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (hf : Marked J b F) (dim : q+(r+1) = d) {t : ℝ} (hw : (t,0) ∈ φ.source)
    (inside : B.incl (φ (t,0)) ∈ P.e.target)
    (A : AxisModel N U) (α : Belt.Param A.domain (Strip k))
    (ha : (t,0) ∈ α.source) (a : Whitney.Sheet N.M k) (ea : a.f = A.incl ∘ α)
    (ht : t ∈ Icc (-1:ℝ) 1) (meet : a.f (t,0) = B.incl (φ (t,0)))
    {s : ℤ} (ss : StripSign F U A α e (t,0) s) :
    Real.sign (projected P a (reader B φ e P t) t).det = (s : ℝ) := by
  obtain ⟨c,L,H,hc,germ,eh,rfl⟩ := ss
  apply sign_ratio e H L
  let f := α.symm ∘ A.patch c.e.symm
  obtain ⟨h0,df,_⟩ := transition A α ha hc c.center
  change f 0 = (t,0) at h0
  have da := a.embedded.1.contMDiffAt (a.opened.mem_nhds (a.contains t ht))
  have hm : a.f (f 0) = B.incl (φ (t,0)) := by rw [h0,meet]
  have dm : ContinuousAt (a.f ∘ f) 0 := by
    apply ContinuousAt.comp _ df.continuousAt
    change ContinuousAt a.f (f 0)
    rw [h0]; exact da.continuousAt
  have hi : a.f (f 0) ∈ P.e.target := hm.symm ▸ inside
  have hr : range (lift N hf) ∈ 𝓝 (a.f (f 0)) := by
    rw [hm,show B.incl (φ (t,0)) = lift N hf (B.param (φ (t,0)),Crossing.disk 0) from
      N.emb.injective (by rw [B.center,lift_eq];rfl)]
    exact mem_interior_iff_mem_nhds.mp (room N hf (by omega) _)
  have hx : A.patch c.e.symm 0 ∈ α.target := by
    rw [show A.patch c.e.symm 0 = α (t,0) from A.param.symm_apply_eq.mpr c.center]
    exact α.map_source ha
  let π₁ := ContinuousLinearMap.fst ℝ (Strip k) (Strip n)
  let g := P.e.symm ∘ a.f
  let u := inverseWall B φ e P
  have eq : π₁ ∘ u ∘ g ∘ f =ᶠ[𝓝 0] e.symm ∘ coordinate F U ∘ c.e := by
    have cp : ContinuousAt (A.patch c.e.symm) 0 :=
      A.param.symm.continuous.continuousAt.comp (c.e.continuousAt c.mem)
    filter_upwards [dm hr,dm (P.e.open_target.mem_nhds hi),
      cp (α.open_target.mem_nhds hx)] with v hv hv' hv''
    obtain ⟨w,hw'⟩ := hv
    have val : F w = N.inc (a.f (f v)) :=
      (lift_eq hf w).symm.trans (congrArg N.inc hw')
    have hit : F w = N.inc (P.e (g (f v))) :=
      val.trans (congrArg N.inc (P.e.right_inv hv').symm)
    have ax : F w = TestSphere.axis U (c.e v) := by
      rw [val,ea]
      change N.inc (A.incl (α (α.symm (A.patch c.e.symm v)))) = _
      rw [show α (α.symm (A.patch c.e.symm v)) = A.patch c.e.symm v from α.right_inv hv'']
      exact A.patch_eq c.e.symm v
    simp only [Function.comp_apply,u,inverseWall_eq B φ e P hf hit,coordinate_eq hf ax]
    rfl
  have dg : ContDiffAt ℝ ∞ g (f 0) := contMDiffAt_iff_contDiffAt.mp
    ((P.backward.contMDiffAt (P.e.open_target.mem_nhds hi)).comp (f 0) (by rw [h0]; exact da))
  have du : ContDiffAt ℝ ∞ u (g (f 0)) := by
    unfold g
    rw [Function.comp_apply,hm]
    exact (regular_wall B φ e P hf dim hw inside).1
  have lhs := π₁.hasFDerivAt.comp 0 ((du.differentiableAt (by simp)).hasFDerivAt.comp 0
    ((dg.differentiableAt (by simp)).hasFDerivAt.comp 0
      (show HasFDerivAt f (fderiv ℝ f 0) 0 from (df.differentiableAt (by simp)).hasFDerivAt)))
  have rhs := e.symm.toContinuousLinearMap.hasFDerivAt.comp 0 germ.2.2
  have de := lhs.unique (rhs.congr_of_eventuallyEq eq)
  rw [show g (f 0) = P.e.symm (B.incl (φ (t,0))) from congrArg P.e.symm hm,h0] at de
  intro v
  rw [eh,e.symm_apply_apply]
  exact DFunLike.congr_fun de v

lemma compare_readers (B : AxisModel N F) (φ : Belt.Param B.domain (Strip n))
    (e : Strip k ≃L[ℝ] V q) (P : PlaneTube dsk k n)
    (hf : Marked J b F) (dim : q+(r+1) = d)
    (line : ∀ t ∈ Icc (-1:ℝ) 1, (t,0) ∈ φ.source)
    (inside : ∀ t ∈ Icc (-1:ℝ) 1, B.incl (φ (t,0)) ∈ P.e.target)
    (a : Whitney.Sheet N.M n) (ha : a.f = B.incl ∘ φ) :
    let G := reader B φ e P
    Real.sign (jac (G (-1))) = Real.sign (jac (G 1)) ∧ jac (G (-1)) ≠ 0 := by
  intro G
  have bj : ∀ t ∈ Icc (-1:ℝ) 1, Function.Bijective (G t) :=
    fun t ht => (regular_wall B φ e P hf dim (line t ht) (inside t ht)).2
  refine ⟨jac_sign G ?_ bj,jac_ne _ (bj _ (by simp))⟩
  have cy : ContinuousOn (fun t => P.e.symm (B.incl (φ (t,0)))) (Icc (-1:ℝ) 1) := by
    have ca : ContinuousOn (fun t => a.f (t,0)) (Icc (-1:ℝ) 1) :=
      a.embedded.1.continuousOn.comp (by fun_prop) (fun t ht => a.contains t ht)
    rw [ha] at ca
    exact P.e.continuousOn_symm.comp ca (fun t ht => inside t ht)
  intro v t ht
  have sm := (regular_wall B φ e P hf dim (line t ht) (inside t ht)).1
  exact ((sm.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := v))).comp_continuousWithinAt (f := fun t : ℝ => P.e.symm (B.incl (φ (t,0)))) (cy t ht)

lemma finish_signs (j l x y : ℝ) (s : ℤ) (ne : s ≠ 0) (nj : j ≠ 0)
    (same : Real.sign j = Real.sign l)
    (left : Real.sign (j*x) = s * Real.sign (-(-1)))
    (right : Real.sign (l*y) = ((-s : ℤ) : ℝ) * Real.sign (-1)) :
    x ≠ 0 ∧ Real.sign x = Real.sign y := by
  rw [sign_mul,same,neg_neg,Real.sign_one,mul_one] at left
  rw [sign_mul,Int.cast_neg,Real.sign_of_neg (show (-1:ℝ) < 0 by norm_num),neg_mul_neg,mul_one] at right
  constructor
  · intro h
    rw [h,Real.sign_zero,mul_zero] at left
    exact ne (by exact_mod_cast left.symm)
  · apply mul_left_cancel₀ (show Real.sign l ≠ 0 from same ▸ mt Real.sign_eq_zero_iff.mp nj)
    exact left.trans right.symm

theorem corner_signs : CornerSigns := by
  intro d q r R J b N C B F T hq hd dim hf ht reg rep u hu cu x y bad w dsk P inside z t m gen sx sy
  obtain ⟨v,cv,hv⟩ := rep
  let A : AxisModel N T := ⟨C.toStratum,C.dim,u,cu,hu⟩
  let D : AxisModel N F := ⟨B.toStratum,by rw [B.dim,N.dim]; omega,v,cv,hv⟩
  have rank : Module.finrank ℝ (Strip (q-1)) = Module.finrank ℝ (V q) := by
    simp [Strip,Block,V,Module.finrank_prod]
    omega
  let e := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq rank).some.toContinuousLinearEquiv
  let p : C(unitInterval,Strip (q-1)) := ⟨fun t => (Belt.segment t,0),by unfold Belt.segment; fun_prop⟩
  obtain ⟨s,sa,sb⟩ := strip_signs (F := F) A w.first.φ e p
    (fun t => w.first.line _ (Belt.segment_mem t)) (x := (-1,0)) (y := (1,0))
    (by simp [p,Belt.segment]) (by norm_num [p,Belt.segment]) sx sy
  have ns : s ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := sa
    unfold LinearSignSpec.sign
    split <;> split <;> norm_num
  let G := reader D w.second.φ e P
  have read := compare_readers D w.second.φ e P hf dim w.second.line
    (fun t ht => (inside t ht).2) w.second.sheet rfl
  intro δ
  have corner (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1)
      (meet : w.first.sheet.f (a,0) = w.second.sheet.f (a,0))
      (i : ℤ) (si : StripSign F T A w.first.φ e (a,0) i) :
      Real.sign (jac (G a) * δ a) = (i : ℝ) * Real.sign (-a) := by
    have prod := corner_product P w.first.sheet w.second.sheet (G a) a
      (reader_right D w.second.φ e P hf dim (w.second.line a ha) (inside a ha).2
        w.second.sheet rfl ha)
    have ps := reader_left D w.second.φ e P hf dim (w.second.line a ha) (inside a ha).2
      A w.first.φ (w.first.line a ha) w.first.sheet rfl ha meet si
    unfold δ
    rw [prod,sign_mul]
    exact congrArg (· * Real.sign (-a)) ps
  exact finish_signs _ _ _ _ s ns read.2 read.1
    (corner (-1) (by simp) (w.first.left.trans w.second.left.symm) _ sa)
    (corner 1 (by simp) (w.first.right.trans w.second.right.symm) _ sb)

end IndexGeometry.TOP08.LayerPair.Frames

namespace IndexGeometry.TOP08.LayerPair
theorem pair : pairType := Frames.pair_of_corner_signs Frames.corner_signs
end IndexGeometry.TOP08.LayerPair
