import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTransitions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTForward
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTOperations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTStable

/-!
# Structured Pontryagin–Thom over a space

The inverse reads a compact labeled zero set. The proof first descends
this construction through the finite-stage relations. The addition and
multiplication calculations then identify the zero sets of pinched and
smashed representatives. In `pontryaginThom` the two inverse laws use the
forward descent and continuous-data recovery theorems.

For a CW complex, `Colimit.ThomModel.iso` evaluates the resulting collapse
in the additive stable group. Its formulas are `iso_collapse`, `iso_extract`,
`additive`, `natural` and `product`. The last part proves `ring_product`,
which identifies the operation in `product` with the multiplication of
Theorem 4.3 on stabilized sphere representatives.
-/

noncomputable section
open Set Filter Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.Result44
open BordismSpec Result41Spec StructuredZeroSpec Result44Spec
open NormalTransport.Stages

variable {G : StructureGroup} {n m r q d l : ℕ} {X Y : TopCat.{0}} {K L : Labels}

def Represents (f : Map G r q d X) (A : Cycle G n X) : Prop :=
  ∃ g, f.f.HomotopicRel g.f {∞} ∧ Regular g ∧ Extracts g A

lemma exists_rep (ha : Admissible G r q) [CompactSpace X] [T2Space X]
    (hd : d = n+r) (f : Map G r q d X) : ∃ A : Cycle G n X, Represents f A := by
  let K : Labels := ⟨X,inferInstance,inferInstance⟩
  obtain ⟨g,hg,H⟩ := PTTransitions.approx (K := K) ha f
  obtain ⟨A,e⟩ := StructuredZero.extraction G r q ha X n d hd g hg
  exact ⟨A,g,H,hg,e⟩

lemma same (ha : Admissible G r q) [CompactSpace X] [T2Space X]
    {f g : Map G r q d X} {A B : Cycle G n X} (a : Represents f A)
    (b : Represents g B) (p : f.f.HomotopicRel g.f {∞}) : cls A = cls B := by
  obtain ⟨u,hu,ru,eu⟩ := a
  obtain ⟨v,hv,rv,ev⟩ := b
  obtain ⟨H⟩ := (hu.symm.trans p).trans hv
  obtain ⟨_,_,_,_,_,T,_,h₀,h₁⟩ := StructuredZero.relative G r q ha X n d u v A B
    ru rv eu ev H.toHomotopy.toContinuousMap
    ⟨fun t => (H.eq_fst t (mem_singleton _)).trans u.based,H.apply_zero,H.apply_one⟩
  exact Quot.sound (show Bordant A B from ⟨⟨T,A,B,.refl A,.refl B,h₀,h₁⟩⟩)

lemma label_regular {u : C(K.K,L.K)} {f : Map G r q d K.K} {g : Map G r q d L.K}
    (h : LabelsMap u f g) (hf : Regular f) : Regular g := by
  intro x hx
  obtain ⟨v,b,a,s,hv,hs,hb,ha,e⟩ := hf x ((h x).2.1.mp hx)
  refine ⟨v,b,u ∘ a,s,hv,hs,hb,u.continuous.continuousAt.comp ha,?_⟩
  filter_upwards [e] with y hy
  obtain ⟨hz,P,E,he,sg,hr⟩ := hy
  exact ⟨(h y).2.1.trans hz,P,E,he,sg,(h y).2.2 _ _ _ hr⟩

lemma label_extract {u : C(K.K,L.K)} {f : Map G r q d K.K} {g : Map G r q d L.K}
    {A : Cycle G n K.K} (h : LabelsMap u f g) (ha : Extracts f A) :
    Extracts g (relabel u A) := by
  obtain ⟨hd,hr,hq,hz,e⟩ := ha
  refine ⟨hd,hr,hq,Eq.trans (show zeros g = zeros f from Set.ext fun x => (h x).2.1) hz,?_⟩
  intro x
  obtain ⟨P,v,hp,hr,sm,hv,dv⟩ := e x
  refine ⟨P,v,hp,(h _).2.2 _ _ _ hr,sm,?_,dv⟩
  filter_upwards [hv] with y hy
  obtain ⟨Q,t,ht⟩ := hy
  exact ⟨Q,u t,(h y).2.2 _ _ _ ht⟩

lemma include_regular {f : Map G r q d K.K} {g : Map G r (q+l) d K.K}
    (hl : Room G l) (h : Include f g) (hf : Regular f) : Regular g := by
  intro x hx
  obtain ⟨v,b,a,s,hv,hs,hb,ha,e⟩ := hf x ((h x).2.1.mp hx)
  let i := widening q hl
  let J := i.L.toContinuousLinearMap
  refine ⟨v,fun j y => J (b j y),a,s,hv,hs,?_,ha,?_⟩
  · intro j
    obtain ⟨U,o,m,c⟩ := hb j
    exact ⟨U,o,m,J.contDiff.comp_contDiffOn c⟩
  filter_upwards [e] with y hy
  obtain ⟨hz,P,E,he,sg,hr⟩ := hy
  let D := StructuredZeroCore.selfDatum P
  refine ⟨(h y).2.1.trans hz,(i.change D).plane,E.map (i.equiv P.space),?_,?_,?_⟩
  · intro j
    rw [← he j]
    rfl
  · change P.sign ((E.map (i.equiv P.space)).map (i.equiv P.space).symm) = s
    convert sg using 2
    ext j
    simp
  · simp only [← map_smul,← map_sum]
    exact (h y).2.2 _ D _ (i.carries D) _ _ hr

lemma include_extract {f : Map G r q d K.K} {g : Map G r (q+l) d K.K}
    {A : Cycle G n K.K} (hl : Room G l) (h : Include f g) (ha : Extracts f A) :
    Extracts g (widen A hl) := by
  obtain ⟨hd,hr,hq,hz,e⟩ := ha
  subst d r q
  let i := widening A.q hl
  let J := i.L.toContinuousLinearMap
  refine ⟨rfl,rfl,rfl,Eq.trans (show zeros g = zeros f from Set.ext fun x => (h x).2.1) hz,?_⟩
  intro x
  obtain ⟨P,v,hp,hr,⟨U,o,m,c⟩,hv,dv⟩ := e x
  obtain rfl := eq_of_heq hp
  have R := (h _).2.2 _ (A.data x) _ (i.carries _) _ _ hr
  change Reads _ _ (J 0) _ at R
  rw [map_zero] at R
  refine ⟨_,J ∘ v,HEq.rfl,R,⟨U,o,m,J.contDiff.comp_contDiffOn c⟩,?_,?_⟩
  · filter_upwards [hv] with y hy
    obtain ⟨Q,t,ht⟩ := hy
    exact ⟨_,t,(h y).2.2 _ (StructuredZeroCore.selfDatum Q) _ (i.carries _) _ _ ht⟩
  · intro w
    have diff := (c.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
    rw [fderiv_comp _ J.differentiableAt diff,ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply,dv w]
    rfl

def value (s : Stage G n X) : Result41Spec.Classes G n X :=
  Result41.push s.i (cls (exists_rep s.ok s.size s.rep).choose)

lemma value_eq (s : Stage G n X) {A : Cycle G n s.labels.K} (h : Represents s.rep A) :
    value s = cls (relabel s.i A) :=
  congrArg (Result41.push s.i) (same s.ok (exists_rep s.ok s.size s.rep).choose_spec h (.refl _))

lemma value_regular {i : C(K.K,X)} {h : d = n+r} {a : Admissible G r q}
    {f : Map G r q d K.K} {A : Cycle G n K.K} (hf : Regular f) (e : Extracts f A) :
    value (G := G) (n := n) ⟨K,i,r,q,d,h,a,f⟩ = cls (relabel i A) :=
  value_eq _ ⟨f,.refl _,hf,e⟩

lemma respects (s t : Stage G n X) (p : Step G n X s t) : value s = value t := by
  cases p with
  | @path K i r q d h a f g H =>
    exact congrArg (Result41.push i) (same a (exists_rep a h f).choose_spec
      (exists_rep a h g).choose_spec H)
  | @susp K i r q d l h a b f g hl hf H =>
    obtain ⟨A,e⟩ := StructuredZero.extraction G r q a K.K n d h f hf
    rw [value_regular hf e,value_regular (StructuredZeroCore.susp_regular hl H hf)
      (StructuredZeroCore.susp_extract hl H e)]
    exact Result41.cls_stable ⟨.add (Result41.mapStab i (grows A hl))⟩
  | @inc K i r q d l h a b f g hl hf H =>
    obtain ⟨A,e⟩ := StructuredZero.extraction G r q a K.K n d h f hf
    have room : Room G l := ⟨hl,fun e => (a.1 e).elim⟩
    rw [value_regular hf e,value_regular (include_regular room H hf) (include_extract room H e)]
    exact Result41.cls_stable ⟨.includeStage (Result41.mapStage i (widens A room))⟩
  | @label K L i r q d h a f g u hf H =>
    obtain ⟨A,e⟩ := StructuredZero.extraction G r q a K.K n d h f hf
    rw [value_regular hf e,value_regular (label_regular H hf) (label_extract H e)]
    rfl

def zeroSet : Stem G n X → Result41Spec.Classes G n X := Quot.lift value respects

theorem natural (u : C(X,Y)) (s : Stage G n X)
    {p : Result41Spec.Classes G n X → Result41Spec.Classes G n Y} (hp : Pushes u p) :
    zeroSet (entry (s.post u)) = p (zeroSet (entry s)) :=
  (hp (relabel s.i (exists_rep s.ok s.size s.rep).choose)).symm

theorem recollapse (s : Stage G n X) :
    ∃ (A : Cycle G n s.labels.K) (g : Map G s.r s.q s.d s.labels.K),
      zeroSet (entry s) = cls (relabel s.i A) ∧ Collapse A g ∧
      s.rep.f.HomotopicRel g.f {∞} ∧ entry s = entry {s with rep := g} := by
  obtain ⟨A,f,H,hf,e⟩ := exists_rep s.ok s.size s.rep
  obtain ⟨g,hg,H'⟩ := StructuredZero.inverse G _ _ s.ok s.labels.K n s.d f A hf e
  exact ⟨A,g,value_eq s ⟨f,H,hf,e⟩,hg,H.trans H',Quot.sound (.path (H.trans H'))⟩

open JointGeometry.UniversalBundle StructuredZeroCore

theorem zeroLaw : Result44Spec.zeroLaw := by
  intro G n X
  exact ⟨zeroSet,fun s A hf e => value_eq s ⟨_,.refl _,hf,e⟩,recollapse⟩

theorem regular_collapse {A : Cycle G n K.K} {f : Map G A.r A.q A.d K.K}
    (hG : G ≠ .framed) (i : C(K.K,X)) (hc : Collapse A f) (hf : Regular f) :
    zeroSet (entry (G := G) (n := n) ⟨K,i,A.r,A.q,A.d,A.size,
      ⟨hG,A.fits,A.unitaryStage⟩,f⟩) = cls (relabel i A) :=
  value_regular hf (PTSmoothing.extracts_of_regular hc hf)

/-- Every geometric class admits compact labels and positive even rank.
Use the manifold itself as label space before applying its given map. -/
theorem compact_labels (x : Result41Spec.Classes G n X) :
    ∃ (K : Labels) (i : C(K.K,X)) (A : Cycle G n K.K),
      0 < A.r ∧ Even A.r ∧ cls (relabel i A) = x := by
  induction x using Quot.inductionOn with
  | _ B =>
    obtain ⟨D,h,hr,he,_⟩ := Result41.evenStages B 1
    let K : Labels := ⟨TopCat.of D.M,D.closed.1,inferInstanceAs (T2Space D.M)⟩
    let A : Cycle G n K.K := { D with label := ContinuousMap.id D.M }
    refine ⟨K,D.label,A,hr,he,?_⟩
    exact (Result41.cls_stable ⟨.add h⟩).symm

/-- All stable classes admit an actual collapse representative of positive
rank, including classes initially presented at rank zero. -/
theorem positive_collapse (y : Stem G n X) :
    ∃ (s : Stage G n X) (A : Cycle G n s.labels.K), 0 < A.r ∧
      Collapse A s.rep ∧ entry s = y ∧ cls (relabel s.i A) = zeroSet y := by
  induction y using Quot.inductionOn with
  | _ s =>
    obtain ⟨A,f,H,hf,e⟩ := exists_rep s.ok s.size s.rep
    have hl : CanAdd G 2 := fun _ => even_two
    obtain ⟨g,hs,_⟩ := StructuredZero.stabilization G _ _ s.ok s.labels.K s.d f 2 hl
    have ok : Admissible G (s.r+2) (s.q+2) :=
      ⟨s.ok.1,Nat.add_le_add_right s.ok.2.1 2,
        fun h => ⟨(s.ok.2.2 h).1.add even_two,(s.ok.2.2 h).2.add even_two⟩⟩
    let t : Stage G n X := ⟨s.labels,s.i,s.r+2,s.q+2,s.d+2,
      by rw [s.size,Nat.add_assoc],ok,g⟩
    have eq : entry s = entry t :=
      (show entry s = entry {s with rep := f} from Quot.sound (.path H)).trans
        (Quot.sound (.susp hl hf hs))
    obtain ⟨B,p,hB,cp,_,ep⟩ := recollapse t
    have pos : 0 < B.r := by rw [cp.choose_spec.1]; exact Nat.succ_pos _
    exact ⟨{t with rep := p},B,pos,cp,(eq.trans ep).symm,
      hB.symm.trans (congrArg zeroSet eq.symm)⟩

def post (u : C(X,Y)) : Stem G n X → Stem G n Y :=
  Quot.lift (fun s => entry (s.post u)) (by
    intro s t h
    apply Quot.sound
    cases h with
    | path p => exact .path p
    | susp l r p => exact .susp l r p
    | inc l r p => exact .inc l r p
    | @label K L i r q d h a f g v R p => exact .label (i := u.comp i) v R p)

theorem zeroSet_post (u : C(X,Y)) (y : Stem G n X) :
    zeroSet (post u y) = Result41.push u (zeroSet y) :=
  Quot.inductionOn y fun s => natural u s (Result41.push_spec u)

open FramedCollapseSpec (S SmoothNear)
namespace Addition
variable {f g p : Map G r q d X} {A B C : Cycle G n X}

lemma carries_identity {a b : Datum G r d q} (h : Carries a b id id) : a = b := by
  have hn : a.normal = b.normal := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      obtain ⟨v,e,_⟩ := h.2.1 ⟨x,hx⟩
      exact (show v.val = x from e) ▸ v.property
    · rw [a.iso.finrank_eq,b.iso.finrank_eq,a.plane.rank,b.plane.rank]
  have hp : a.plane.space = b.plane.space := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      obtain ⟨u,hu⟩ := a.iso.surjective ⟨x,hx⟩
      obtain ⟨v,_,e⟩ := h.2.1 u
      rw [hu] at e
      exact (show (b.iso v).val = x from e) ▸ (b.iso v).property
    · rw [a.plane.rank,b.plane.rank]
  rcases a with ⟨N,⟨P,_,_,_,s,_,_⟩,i⟩
  rcases b with ⟨M,⟨Q,_,_,_,t,_,_⟩,j⟩
  change N = M at hn
  change P = Q at hp
  subst M Q
  have hij : i = j := by
    apply LinearEquiv.ext
    intro u
    obtain ⟨v,hv,e⟩ := h.2.1 u
    have : v = u := Subtype.ext hv
    subst v
    exact Subtype.ext e.symm
  subst j
  have st : s = t := by
    funext b
    let u := b.map i.symm
    obtain ⟨v,e,_,hv⟩ := h.2.2 u
    have : v = u := by ext k : 1; exact Subtype.ext (hv k)
    subst v
    change t (u.map i) = s (u.map i) at e
    have E : u.map i = b := by ext; simp [u]
    rw [E] at e
    exact e.symm
  subst t
  rfl

/-- Data of an extracted zero at a single point, in fixed coordinates. -/
def AtZero (p : Map G r q d X) (y : V d) (a : Datum G r d q) (t : X) :=
  ∃ v : V d → V q, Reads (p.f ↑y) a.plane 0 t ∧ SmoothNear v y ∧
    (∀ᶠ z : V d in 𝓝 y, ∃ Q u, Reads (p.f ↑z) Q (v z) u) ∧
    ∀ w : a.normal, fderiv ℝ v y w.val = (a.iso w).val

def LocalData (p : Map G r q d X) (A : Cycle G n X) (hd : A.d = d) (hq : A.q = q)
    (x : A.M) : Prop :=
  ∃ (P : Grass G r q) (v : V d → V q), HEq (A.data x).plane P ∧
    Reads (p.f ↑(resize hd (A.emb x))) P 0 (A.label x) ∧ SmoothNear v (resize hd (A.emb x)) ∧
    (∀ᶠ z : V d in 𝓝 (resize hd (A.emb x)), ∃ Q u, Reads (p.f ↑z) Q (v z) u) ∧
    ∀ w : (A.data x).normal, fderiv ℝ v (resize hd (A.emb x)) (resize hd w.val) =
      resize hq ((A.data x).iso w).val

lemma local_transport {a : Datum G r d q} {s e k : ℕ} {b : Datum G s e k}
    {hd : d = e} {hq : q = k} (h : Carries a b (resize hd) (resize hq))
    {t : X} {y : V d} (hz : AtZero p y a t) :
    ∃ (P : Grass G r q) (v : V d → V q), HEq b.plane P ∧
      Reads (p.f ↑y) P 0 t ∧ SmoothNear v y ∧
      (∀ᶠ z : V d in 𝓝 y, ∃ Q u, Reads (p.f ↑z) Q (v z) u) ∧
      ∀ w : b.normal, fderiv ℝ v y (resize hd.symm w.val) =
        resize hq.symm (b.iso w).val := by
  have hr := h.1
  subst s e k
  obtain rfl := carries_identity h
  obtain ⟨v,he⟩ := hz
  exact ⟨_,v,HEq.rfl,he⟩

lemma in_image (hf : Extracts f A) (hd : A.d = d) (x : V d) :
    Hit (f.f ↑x) ↔ x ∈ range (resize hd ∘ A.emb) := by
  obtain ⟨_,_,_,e,_⟩ := hf
  exact Set.ext_iff.mp e x

lemma component_data {i : A.M → C.M} (hi : Component A C i) (hf : Extracts f A)
    (he : ∀ x : V d, Hit (f.f ↑x) → ∀ᶠ y : V d in 𝓝 x, p.f ↑y = f.f ↑y)
    (hd : C.d = d) (hq : C.q = q) (x : A.M) : LocalData p C hd hq (i x) := by
  obtain ⟨a,b,c,hz,H⟩ := hf
  subst a b c
  obtain ⟨_,j,k,_,hi⟩ := hi
  obtain ⟨e,l,car⟩ := hi x
  obtain ⟨P,v,ep,R,Sv,hv,dv⟩ := H x
  obtain rfl := eq_of_heq ep
  have eq := he (A.emb x) ⟨_,_,R⟩
  have hp : AtZero p (A.emb x) (A.data x) (A.label x) := by
    refine ⟨v,eq.self_of_nhds.symm ▸ R,Sv,?_,dv⟩
    filter_upwards [eq,hv] with y ey hy
    rwa [ey]
  unfold LocalData
  rw [e,l,show resize hd (resize j (A.emb x)) = A.emb x from
    (show ∀ {u v} (h : u = v) (x : V u), resize h.symm (resize h x) = x by
      intro u v h x; subst v; rfl) j _]
  exact local_transport car hp

/-- On one half of the pinched sphere the homotopy is retained, on the
other half it is constant. Both definitions agree on the common frontier. -/
lemma restrict_half {E F : Set (S d)} (oE : IsOpen E) (oF : IsOpen F)
    (dis : Disjoint E F) (H : C(I × S d, Target G r q X))
    (h : Hom p g H) (hg : Regular g)
    (outside : ∀ t x, x ∉ E → x ∉ F → H (t,x) = (Target G r q X).point)
    (start : ∀ x, (x ∈ E → f.f x = p.f x) ∧ (x ∉ E → f.f x = (Target G r q X).point))
    (miss : ¬Hit (Target G r q X).point) :
    ∃ v : Map G r q d X, f.f.HomotopicRel v.f {∞} ∧ Regular v ∧
      (∀ x : V d, Hit (v.f ↑x) ↔ ↑x ∈ E ∧ Hit (g.f ↑x)) ∧
      ∀ x : V d, Hit (v.f ↑x) → ∀ᶠ y : V d in 𝓝 x, g.f ↑y = v.f ↑y := by
  classical
  let pt := (Target G r q X).point
  let D (z : I × S d) := if z.2 ∈ E then H z else pt
  have cd : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases he : z.2 ∈ E
    · apply H.continuous.continuousAt.congr
      filter_upwards [(oE.preimage continuous_snd).mem_nhds he] with w hw
      exact (ite_eq_left (show w.2 ∈ E from hw)).symm
    by_cases hf : z.2 ∈ F
    · apply (continuousAt_const (y := pt)).congr
      filter_upwards [(oF.preimage continuous_snd).mem_nhds hf] with w hw
      exact (ite_eq_right (show w.2 ∉ E from fun e => Set.disjoint_left.mp dis e hw)).symm
    have hz : H z = pt := outside z.1 z.2 he hf
    rw [ContinuousAt,show D z = pt from ite_eq_right he]
    apply tendsto_def.mpr
    intro U hu
    filter_upwards [H.continuous.continuousAt.eventually
      (show U ∈ 𝓝 (H z) by rw [hz]; exact hu)] with w hw
    change D w ∈ U
    unfold D
    split
    · exact hw
    · exact mem_of_mem_nhds hu
  have base (t : I) : D (t,∞) = pt := by simp [D,h.1,pt]
  let v : Map G r q d X := ⟨⟨fun x => D (1,x),cd.comp (continuous_const.prodMk continuous_id)⟩,base 1⟩
  have onE {x : S d} (hx : x ∈ E) : v.f x = g.f x :=
    (show D (1,x) = H (1,x) from ite_eq_left hx).trans (h.2.2 x)
  have hits (x : V d) : Hit (v.f ↑x) ↔ ↑x ∈ E ∧ Hit (g.f ↑x) := by
    by_cases hx : (↑x : S d) ∈ E
    · simp [onE hx,hx]
    · have off : v.f ↑x = pt := ite_eq_right hx
      simp [off,hx,pt,miss]
  have germ (x : V d) (hx : Hit (v.f ↑x)) :
      ∀ᶠ y : V d in 𝓝 x, g.f ↑y = v.f ↑y := by
    filter_upwards [(oE.preimage OnePoint.continuous_coe).mem_nhds
      ((hits x).mp hx).1] with y hy
    exact (onE hy).symm
  refine ⟨v,⟨{ toFun := D,continuous_toFun := cd,map_zero_left := ?_,
                map_one_left := fun _ => rfl,prop' := ?_ }⟩,?_,hits,germ⟩
  · intro x
    by_cases hx : x ∈ E
    · exact (show D (0,x) = H (0,x) from ite_eq_left hx).trans
        ((h.2.1 x).trans ((start x).1 hx).symm)
    · exact (show D (0,x) = pt from ite_eq_right hx).trans ((start x).2 hx).symm
  · rintro t x rfl
    exact (base t).trans f.based.symm
  · intro x hx
    obtain ⟨u,b,a,s,hu,hs,hb,ha,e⟩ := hg x ((hits x).mp hx).2
    refine ⟨u,b,a,s,hu,hs,hb,ha,?_⟩
    filter_upwards [germ x hx,e] with y eq hy
    rwa [← eq]

def Half (i : Fin d) (R : ℝ → Prop) : Set (S d) :=
  OnePoint.some '' {x : V d | R (x i)}

lemma half_mem (i : Fin d) (R : ℝ → Prop) (x : V d) :
    (↑x : S d) ∈ Half i R ↔ R (x i) :=
  OnePoint.coe_injective.mem_set_image

structure Parts (f g p : Map G r q d X) : Prop where
  cover : ∀ x : V d, Hit (p.f ↑x) ↔ Hit (f.f ↑x) ∨ Hit (g.f ↑x)
  dis : ∀ x : V d, Hit (f.f ↑x) → ¬Hit (g.f ↑x)
  left : ∀ x : V d, Hit (f.f ↑x) → ∀ᶠ y : V d in 𝓝 x, p.f ↑y = f.f ↑y
  right : ∀ x : V d, Hit (g.f ↑x) → ∀ᶠ y : V d in 𝓝 x, p.f ↑y = g.f ↑y

lemma divide (i : Fin d)
    (h : ∀ x : V d, (0 ≤ x i → f.f ↑x = (Target G r q X).point) ∧
      (x i ≤ 0 → g.f ↑x = (Target G r q X).point) ∧
      p.f ↑x = if x i < 0 then f.f ↑x else g.f ↑x)
    {u : Map G r q d X} (hu : Regular u) {H : C(I × S d, Target G r q X)}
    (hh : Hom p u H)
    (keep : ∀ t x, p.f x = (Target G r q X).point → H (t,x) = (Target G r q X).point)
    (miss : ¬Hit (Target G r q X).point) :
    ∃ v w : Map G r q d X, f.f.HomotopicRel v.f {∞} ∧ g.f.HomotopicRel w.f {∞} ∧
      Regular v ∧ Regular w ∧ Parts v w u := by
  let E := Half i (· < 0)
  let F := Half i (0 < ·)
  have oE : IsOpen E := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_apply i) continuous_const)
  have oF : IsOpen F := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (continuous_apply i))
  have e (x : V d) : (↑x : S d) ∈ E ↔ x i < 0 := half_mem i _ x
  have a (x : V d) : (↑x : S d) ∈ F ↔ 0 < x i := half_mem i _ x
  have dis : Disjoint E F := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    exact (a x).mp hy |>.not_ge (le_of_lt hx)
  have off : ∀ t x, x ∉ E → x ∉ F → H (t,x) = (Target G r q X).point := by
    intro t x ne na
    apply keep
    cases x with
    | none => exact p.based
    | some x =>
      change p.f ↑x = _
      rw [(h x).2.2,ite_eq_right (mt (e x).mpr ne)]
      exact (h x).2.1 (le_of_not_gt (mt (a x).mpr na))
  obtain ⟨v,hv,rv,zv,ev⟩ := restrict_half (f := f) oE oF dis H hh hu off (by
    intro x
    cases x with
    | none => exact ⟨fun _ => f.based.trans p.based.symm,fun _ => f.based⟩
    | some x =>
      refine ⟨fun hx => ?_,fun hx => (h x).1 (le_of_not_gt (mt (e x).mpr hx))⟩
      change f.f ↑x = p.f ↑x
      rw [(h x).2.2,ite_eq_left ((e x).mp hx)]) miss
  obtain ⟨w,hw,rw',zw,ew⟩ := restrict_half (f := g) oF oE dis.symm H hh hu
    (fun t x na ne => off t x ne na) (by
    intro x
    cases x with
    | none => exact ⟨fun _ => g.based.trans p.based.symm,fun _ => g.based⟩
    | some x =>
      refine ⟨fun hx => ?_,fun hx => (h x).2.1 (le_of_not_gt (mt (a x).mpr hx))⟩
      change g.f ↑x = p.f ↑x
      rw [(h x).2.2,ite_eq_right (not_lt.mpr ((a x).mp hx).le)]) miss
  refine ⟨v,w,hv,hw,rv,rw',?_,?_,ev,ew⟩
  · intro x
    rw [zv,zw]
    constructor
    · intro hit
      by_cases he : (↑x : S d) ∈ E
      · exact .inl ⟨he,hit⟩
      right
      refine ⟨?_,hit⟩
      by_contra ha
      exact miss (((hh.2.2 ↑x).symm.trans (off 1 ↑x he ha)) ▸ hit)
    · exact fun h => h.elim And.right And.right
  · intro x hx hy
    exact Set.disjoint_left.mp dis ((zv x).mp hx).1 ((zw x).mp hy).1

lemma resize_chain {e k : ℕ} (h : d = e) (j : e = k) (v : V d) :
    resize j (resize h v) = resize (h.trans j) v := by subst e k; rfl

lemma image_component {i : A.M → C.M} (hi : Component A C i) (hf : Extracts f A)
    (hd : C.d = d) (z : V d) : Hit (f.f ↑z) → z ∈ range (resize hd ∘ C.emb) := by
  obtain ⟨_,j,_,_,H⟩ := hi
  intro hz
  obtain ⟨x,rfl⟩ := (in_image hf (j.trans hd) z).mp hz
  exact ⟨i x,by simp only [Function.comp_apply,(H x).1,resize_chain]⟩

lemma union_extract (h : Parts f g p) (hf : Extracts f A) (hg : Extracts g B) :
    ∃ D : Cycle G n X, Union A B D ∧ Extracts p D := by
  obtain ⟨a,b,c,_⟩ := id hf
  obtain ⟨u,v,w,_⟩ := id hg
  have dis : Result41.Apart A B := by
    refine ⟨b.trans v.symm,c.trans w.symm,a.trans u.symm,?_⟩
    intro x y he
    apply h.dis (resize a (A.emb x)) ((in_image hf a _).mpr ⟨x,rfl⟩)
    exact (in_image hg u _).mpr ⟨y,by rw [Function.comp_apply,← he,resize_chain]⟩
  obtain ⟨D,s,_⟩ := dis.split
  refine ⟨D,s.union,?_⟩
  obtain ⟨i,j,hi,hj,bij⟩ := s
  obtain ⟨_,e,k,l,_⟩ := id hi
  let hd := e.symm.trans a
  let hq := k.symm.trans c
  have left := component_data hi hf h.left hd hq
  have right := component_data hj hg h.right hd hq
  have allData : ∀ x, LocalData p D hd hq x := by
    intro x
    obtain ⟨z,rfl⟩ := bij.2 x
    cases z with
    | inl y => exact left y
    | inr y => exact right y
  refine ⟨hd,l.symm.trans b,hq,?_,allData⟩
  ext z
  constructor
  · intro hz
    exact ((h.cover z).mp hz).elim (image_component hi hf hd z) (image_component hj hg hd z)
  · rintro ⟨x,rfl⟩
    obtain ⟨P,_,_,hr,_⟩ := allData x
    exact ⟨P,_,hr⟩

lemma combine (i : Fin d) (hf : ∀ x : V d, 0 ≤ x i → f.f ↑x = (Target G r q X).point)
    (hg : ∀ x : V d, x i ≤ 0 → g.f ↑x = (Target G r q X).point) :
    ∃ p : Map G r q d X, ∀ x : V d, p.f ↑x = if x i < 0 then f.f ↑x else g.f ↑x := by
  classical
  let E := Half i (· < 0)
  let F := Half i (0 < ·)
  have oE : IsOpen E := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_apply i) continuous_const)
  have oF : IsOpen F := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (continuous_apply i))
  have e (x : V d) : (↑x : S d) ∈ E ↔ x i < 0 := half_mem i _ x
  have a (x : V d) : (↑x : S d) ∈ F ↔ 0 < x i := half_mem i _ x
  have sub : E ⊆ Fᶜ := by
    rintro _ ⟨x,hx,rfl⟩ hy
    exact ((a x).mp hy).not_ge (le_of_lt hx)
  have agree : ∀ z ∈ frontier E, f.f z = g.f z := by
    intro z hz
    have he : z ∉ E := fun h => hz.2 (oE.interior_eq.symm ▸ h)
    have ha : z ∉ F := closure_minimal sub oF.isClosed_compl hz.1
    cases z with
    | none => exact f.based.trans g.based.symm
    | some x =>
      exact (hf x (le_of_not_gt (mt (e x).mpr he))).trans (hg x (le_of_not_gt (mt (a x).mpr ha))).symm
  let b (x : S d) := if x ∈ E then f.f x else g.f x
  have cb : Continuous b := Continuous.if (p := fun z => z ∈ E) agree f.f.continuous g.f.continuous
  refine ⟨⟨⟨b,cb⟩,by change b ∞ = _; simp [b,f.based,g.based]⟩,?_⟩
  intro x
  change b ↑x = _
  simp only [b,e x]

open FramedCollapseSpec (Rep)
lemma move_into (f : Map G r q d X) (w : V d) :
    ∃ u : Map G r q d X, f.f.HomotopicRel u.f {∞} ∧
      ∀ x : V d, u.f ↑x ≠ (Target G r q X).point → ‖x-w‖ < 1 := by
  obtain ⟨v,⟨H⟩,hv⟩ := Result42.ball_rep (⟨ContinuousMap.id (S d),rfl⟩ : Rep d d) w
  refine ⟨⟨f.f.comp v.map,by simp [v.based,f.based]⟩,⟨{
    toFun := fun z => f.f (H z)
    continuous_toFun := f.f.continuous.comp H.continuous
    map_zero_left := fun x => congrArg f.f (H.apply_zero x)
    map_one_left := fun x => congrArg f.f (H.apply_one x)
    prop' := fun t x h => congrArg f.f (H.eq_fst t h) }⟩,?_⟩
  exact fun x hx => hv x (fun e => hx ((congrArg f.f e).trans f.based))

lemma common (i : Fin d) (j : C(K.K,X)) (h : d = n+r) (a : Admissible G r q)
    (f g : Map G r q d K.K) :
    ∃ z : Stem G n X, Pinch (entry ⟨K,j,r,q,d,h,a,f⟩) (entry ⟨K,j,r,q,d,h,a,g⟩) z := by
  obtain ⟨v,hv,lv⟩ := move_into f (fun _ => -1)
  obtain ⟨w,hw,lw⟩ := move_into g (fun _ => 1)
  have neg (x : V d) (hx : 0 ≤ x i) : v.f ↑x = (Target G r q K.K).point := by
    by_contra ne
    have t := (norm_le_pi_norm (x - fun _ => -1) i).trans_lt (lv x ne)
    change ‖x i - -1‖ < 1 at t
    rw [Real.norm_eq_abs,abs_lt] at t
    linarith
  have pos (x : V d) (hx : x i ≤ 0) : w.f ↑x = (Target G r q K.K).point := by
    by_contra ne
    have t := (norm_le_pi_norm (x - fun _ => 1) i).trans_lt (lw x ne)
    change ‖x i - 1‖ < 1 at t
    rw [Real.norm_eq_abs,abs_lt] at t
    linarith
  obtain ⟨p,hp⟩ := combine i neg pos
  exact ⟨entry ⟨K,j,r,q,d,h,a,p⟩,K,j,r,q,d,h,a,i,v,w,p,Quot.sound (.path hv.symm),
    Quot.sound (.path hw.symm),rfl,fun x => ⟨neg x,pos x,hp x⟩⟩

lemma keeps_point (G : StructureGroup) (r q : ℕ) (X : TopCat.{0}) (b : Target G r q X)
    (h : Keeps (Target G r q X).point b) : b = (Target G r q X).point := by
  rcases h with ⟨_,e⟩ | ⟨P,_,v,_,x,⟨_,_,hc,he⟩,_⟩
  · exact e
  exact (chart_ne hc (congrArg Prod.fst (read_eq (X := X) hc
    (b := (stage G r q).point) (y := (Spaces.plus X).point) (x := x) he.symm))).elim

theorem pinched_classes {x y w : Stem G n X} (h : Pinch x y w) :
    ∃ A B C : Cycle G n X, Union A B C ∧ zeroSet x = cls A ∧ zeroSet y = cls B ∧ zeroSet w = cls C := by
  obtain ⟨K,j,r,q,d,hd,ha,i,f,g,p,rfl,rfl,rfl,sep⟩ := h
  obtain ⟨u,hu,H,hH,keep⟩ := StructuredZero.approximation G r q ha K.K d p
  have off (t : I) (x : S d) (hx : p.f x = (Target G r q K.K).point) :
      H (t,x) = (Target G r q K.K).point :=
    keeps_point _ _ _ _ _ (hx ▸ keep t x)
  obtain ⟨v,w,hv,hw,rv,rw',parts⟩ := divide i sep hu hH off not_hit
  obtain ⟨A,hA⟩ := StructuredZero.extraction G r q ha K.K n d hd v rv
  obtain ⟨B,hB⟩ := StructuredZero.extraction G r q ha K.K n d hd w rw'
  obtain ⟨C,un,hC⟩ := union_extract parts hA hB
  let s (f : Map G r q d K.K) : Stage G n X := ⟨K,j,r,q,d,hd,ha,f⟩
  have path {a b : Map G r q d K.K} (e : a.f.HomotopicRel b.f {∞}) :
      zeroSet (entry (s a)) = zeroSet (entry (s b)) := congrArg zeroSet (Quot.sound (.path e))
  have hp : p.f.HomotopicRel u.f {∞} := by
    refine ⟨{ toFun := H, continuous_toFun := H.continuous, map_zero_left := hH.2.1,
              map_one_left := hH.2.2, prop' := ?_ }⟩
    rintro t x rfl
    exact (hH.1 t).trans p.based.symm
  exact ⟨_,_,_,Result41.mapUnion j un,(path hv).trans (value_eq (s v) ⟨_,.refl _,rv,hA⟩),
    (path hw).trans (value_eq (s w) ⟨_,.refl _,rw',hB⟩),(path hp).trans (value_eq (s u) ⟨_,.refl _,hu,hC⟩)⟩

theorem pinch_sum {a : Result41Spec.Classes G n X → Result41Spec.Classes G n X → Result41Spec.Classes G n X}
    (ha : Adds a) {x y w : Stem G n X} (h : Pinch x y w) :
    a (zeroSet x) (zeroSet y) = zeroSet w := by
  obtain ⟨A,B,C,hU,hx,hy,hw⟩ := pinched_classes h
  rw [hx,hy,hw,ha A B C hU]

end Addition
end IndexGeometry.TOP05.Result44

namespace IndexGeometry.TOP05.Result44
open BordismSpec Result41Spec StructuredZeroSpec Result44Spec
open FramedCollapseSpec (SmoothNear)

namespace Multiplication
open Result41 Result41.Blocks
variable {s e k : ℕ}

def merge (d e : ℕ) := (Blocks.append d e).toContinuousLinearEquiv

def pairedFun (f : V d → V q) (g : V e → V k) (z : V (d+e)) : V (q+k) :=
  merge q k (f ((merge d e).symm z).1,g ((merge d e).symm z).2)

variable {u : V d → V q} {v : V e → V k} {x : V d} {y : V e}

lemma near_merge {P : V d → Prop} {Q : V e → Prop}
    (hp : ∀ᶠ a in 𝓝 x, P a) (hq : ∀ᶠ b in 𝓝 y, Q b) :
    ∀ᶠ z in 𝓝 (merge d e (x,y)), P ((merge d e).symm z).1 ∧ Q ((merge d e).symm z).2 := by
  have h : Tendsto (merge d e).symm (𝓝 (merge d e (x,y))) (𝓝 (x,y)) := by
    simpa using (merge d e).symm.continuous.tendsto (merge d e (x,y))
  exact (h.fst_nhds.eventually hp).and (h.snd_nhds.eventually hq)

lemma paired_smooth (hu : SmoothNear u x) (hv : SmoothNear v y) :
    SmoothNear (pairedFun u v) (merge d e (x,y)) := by
  obtain ⟨U,o,a,c⟩ := hu
  obtain ⟨V',o',b,c'⟩ := hv
  refine ⟨(merge d e).symm ⁻¹' (U ×ˢ V'), (o.prod o').preimage (merge d e).symm.continuous,
    by simp [a,b],?_⟩
  exact (merge q k).contDiff.comp_contDiffOn
    ((c.comp (contDiff_fst.comp (merge d e).symm.contDiff).contDiffOn (fun _ h => h.1)).prodMk
     (c'.comp (contDiff_snd.comp (merge d e).symm.contDiff).contDiffOn (fun _ h => h.2)))

lemma paired_deriv (hu : SmoothNear u x) (hv : SmoothNear v y) (a : V d) (b : V e) :
    fderiv ℝ (pairedFun u v) (merge d e (x,y)) (merge d e (a,b)) =
      merge q k (fderiv ℝ u x a, fderiv ℝ v y b) := by
  obtain ⟨U,o,h,c⟩ := hu
  obtain ⟨V',o',h',c'⟩ := hv
  let z := merge d e (x,y)
  have ha := (merge d e).symm.hasFDerivAt (x := z)
  have hb := (ContinuousLinearMap.fst ℝ (V d) (V e)).hasFDerivAt.comp z ha
  have hc := (ContinuousLinearMap.snd ℝ (V d) (V e)).hasFDerivAt.comp z ha
  have du : HasFDerivAt u (fderiv ℝ u x)
      ((ContinuousLinearMap.fst ℝ (V d) (V e) ∘ (merge d e).symm) z) := by
    simpa [z] using ((c.contDiffAt (o.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have dv : HasFDerivAt v (fderiv ℝ v y)
      ((ContinuousLinearMap.snd ℝ (V d) (V e) ∘ (merge d e).symm) z) := by
    simpa [z] using ((c'.contDiffAt (o'.mem_nhds h')).differentiableAt (by simp)).hasFDerivAt
  have D := (merge q k).hasFDerivAt.comp z ((du.comp z hb).prodMk (dv.comp z hc))
  change fderiv ℝ _ z _ = _
  rw [show fderiv ℝ (pairedFun u v) z = _ from D.fderiv]
  simp

abbrev taut (P : Grass G r q) : Datum G r q q := ⟨P.space,P,.refl _ _⟩

structure Paired (f : Map G r q d X) (g : Map G s k e Y)
    (p : Map G (r+s) (q+k) (d+e) (TopCat.of (X × Y))) : Prop where
  hits : ∀ x : V d, ∀ y : V e,
    Hit (p.f ↑(merge d e (x,y))) ↔ Hit (f.f ↑x) ∧ Hit (g.f ↑y)
  read : ∀ x : V d, ∀ y : V e, ∀ j l (a : Datum G r j q) (b : Datum G s l k) v w t z,
    Reads (f.f ↑x) a.plane v t → Reads (g.f ↑y) b.plane w z →
    Reads (p.f ↑(merge d e (x,y))) (Blocks.sum a b).plane (merge q k (v,w)) (t,z)

variable {f : Map G r q d X} {g : Map G s k e Y}
  {p : Map G (r+s) (q+k) (d+e) (TopCat.of (X × Y))}

def columns (b : Fin r → V q) (c : Fin s → V k) : Fin (r+s) → V (q+k) :=
  Fin.append (fun i => merge q k (b i,0)) (fun i => merge q k (0,c i))

lemma column_sum (b : Fin r → V q) (c : Fin s → V k) (a : V r) (w : V s) :
    (∑ i, merge r s (a,w) i • columns b c i) =
      merge q k (∑ i, a i • b i,∑ i, w i • c i) := by
  change (∑ i, Fin.append a w i • columns b c i) = _
  rw [Fin.sum_univ_add]
  simp only [columns,Fin.append_left,Fin.append_right,← map_smul,← map_sum,← map_add]
  congr 1
  ext <;> simp [Prod.fst_sum,Prod.snd_sum]

lemma frame_sign (P : Grass G r q) (Q : Grass G s k)
    (b : Module.Basis (Fin r) ℝ P.space) (c : Module.Basis (Fin s) ℝ Q.space) :
    (Blocks.sum (taut P) (taut Q)).plane.sign (frame b c) = P.sign b * Q.sign c := by
  have h := Blocks.sign (taut P) (taut Q) b c
  unfold orient at h
  have hb : b.map (taut P).iso = b := by ext; rfl
  have hc : c.map (taut Q).iso = c := by ext; rfl
  change (Blocks.sum (taut P) (taut Q)).plane.sign
    ((frame b c).map (iso (taut P) (taut Q))) = _ at h
  erw [iso_frame (taut P) (taut Q) b c,hb,hc] at h
  exact h

lemma paired_regular (h : Paired f g p) (hf : Regular f) (hg : Regular g) : Regular p := by
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := (merge d e).surjective z
  obtain ⟨hx,hy⟩ := (h.hits x y).mp hz
  obtain ⟨u,b,a,sgnA,hu,su,hb,ha,H⟩ := hf x hx
  obtain ⟨v,c,t,sgnB,hv,sv,hc,ht,J⟩ := hg y hy
  let D := (merge d e).symm
  refine ⟨pairedFun u v,fun i z => columns (fun j => b j (D z).1) (fun j => c j (D z).2) i,
    fun z => (a (D z).1,t (D z).2),sgnA*sgnB,paired_smooth hu hv,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨⟨l,m⟩,rfl⟩ := (merge r s).surjective w
    obtain ⟨i,rfl⟩ := su l
    obtain ⟨j,rfl⟩ := sv m
    exact ⟨_,paired_deriv hu hv i j⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [columns,Fin.append_left]
      exact paired_smooth (hb i) (v := fun _ => 0) ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const⟩
    | right i =>
      simp only [columns,Fin.append_right]
      exact paired_smooth (u := fun _ => 0) ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const⟩ (hc i)
  · have H : Tendsto D (𝓝 (merge d e (x,y))) (𝓝 (x,y)) := by
      simpa [D] using D.continuous.tendsto (merge d e (x,y))
    unfold ContinuousAt
    simp only [D,ContinuousLinearEquiv.symm_apply_apply]
    exact (ha.tendsto.comp H.fst_nhds).prodMk_nhds (ht.tendsto.comp H.snd_nhds)
  · filter_upwards [near_merge H J] with z hz
    obtain ⟨⟨l,m⟩,rfl⟩ := (merge d e).surjective z
    simp only [D,pairedFun,ContinuousLinearEquiv.symm_apply_apply] at hz ⊢
    obtain ⟨⟨hl,P,B,hB,sB,rB⟩,⟨hm,Q,C,hC,sC,rC⟩⟩ := hz
    refine ⟨?_,(Blocks.sum (taut P) (taut Q)).plane,frame B C,?_,?_,?_⟩
    · rw [h.hits,hl,hm,(merge r s).map_eq_zero_iff,Prod.mk_eq_zero]
    · intro i
      cases i using Fin.addCases with
      | left i => rw [frame_l,columns,Fin.append_left,hB]; rfl
      | right i => rw [frame_r,columns,Fin.append_right,hC]; rfl
    · rw [frame_sign,sB,sC]
    · rw [column_sum]
      exact h.read l m _ _ (taut P) (taut Q) _ _ _ _ rB rC

lemma paired_extract {A : Cycle G n X} {B : Cycle G m Y}
    (h : Paired f g p) (hf : Extracts f A) (hg : Extracts g B) :
    Extracts p (Rectangle.product A B) := by
  obtain ⟨hd,hr,hq,hz,he⟩ := hf
  obtain ⟨hd',hr',hq',hz',he'⟩ := hg
  subst d r q e s k
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · ext z
    constructor
    · obtain ⟨⟨x,y⟩,rfl⟩ := (merge A.d B.d).surjective z
      intro hit
      obtain ⟨hx,hy⟩ := (h.hits x y).mp hit
      change x ∈ zeros f at hx
      change y ∈ zeros g at hy
      rw [hz] at hx
      rw [hz'] at hy
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨(a,b),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      apply (h.hits (A.emb a) (B.emb b)).mpr
      exact ⟨show A.emb a ∈ zeros f by rw [hz]; exact ⟨a,rfl⟩,
        show B.emb b ∈ zeros g by rw [hz']; exact ⟨b,rfl⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨P,u,ep,rp,su,eu,du⟩ := he a
    obtain ⟨Q,v,eq,rq,sv,ev,dv⟩ := he' b
    obtain rfl := eq_of_heq ep
    obtain rfl := eq_of_heq eq
    change SmoothNear u (A.emb a) at su
    change SmoothNear v (B.emb b) at sv
    have read := h.read (A.emb a) (B.emb b) _ _ (A.data a) (B.data b) _ _ _ _ rp rq
    rw [show merge A.q B.q (0,0) = 0 from (merge A.q B.q).map_zero] at read
    refine ⟨(Blocks.sum (A.data a) (B.data b)).plane,pairedFun u v,HEq.rfl,read,
      paired_smooth su sv,?_,?_⟩
    · filter_upwards [near_merge eu ev] with z hz
      obtain ⟨⟨x,y⟩,rfl⟩ := (merge A.d B.d).surjective z
      simp only [pairedFun,ContinuousLinearEquiv.symm_apply_apply] at hz ⊢
      obtain ⟨⟨P,s,hp⟩,⟨Q,t,hq⟩⟩ := hz
      exact ⟨_,(s,t),h.read x y _ _ (taut P) (taut Q) _ _ _ _ hp hq⟩
    · intro w
      obtain ⟨⟨i,j⟩,rfl⟩ := (pair (A.data a).normal (B.data b).normal).surjective w
      change fderiv ℝ (pairedFun u v) (merge A.d B.d (A.emb a,B.emb b))
        (merge A.d B.d (i.val,j.val)) =
        (iso (A.data a) (B.data b) (pair _ _ (i,j))).val
      rw [paired_deriv su sv,iso_pair]
      exact congrArg₂ (fun l m => merge A.q B.q (l,m)) (du i) (dv j)

lemma cross_even {c : Result41Spec.Classes G n X → Result41Spec.Classes G m Y → Result41Spec.Classes G (n+m) (X × Y)}
    (hc : Crosses c) (A : Cycle G n X) (B : Cycle G m Y) (a : Even A.r) (b : Even B.r) :
    c (cls A) (cls B) = cls (Rectangle.product A B) := by
  obtain ⟨C,hC⟩ := Result41.products A B
  rw [hc A B C hC]
  obtain ⟨P,Q,hP,hQ,h⟩ := hC
  have e : cls (Rectangle.product P Q) = cls (Rectangle.product A B) :=
    Result41.exact_cls.mpr (Rectangle.compatible_of_growth Motion.growth h.1 a h.2.1 b
      (Result41.exact_cls.mp (Result41.cls_stable ⟨.add hP⟩).symm)
      (Result41.exact_cls.mp (Result41.cls_stable ⟨.add hQ⟩).symm))
  exact (Blocks.product_unique h).symm.trans e

lemma from_block (a : Stage G n X) (b : Stage G m Y) {p} (h : Block a b p) : Paired a.rep b.rep p := by
  have read (x : V a.d) (y : V b.d) (j l : ℕ) (D : Datum G a.r j a.q) (E : Datum G b.r l b.q)
      v w t z (hv : Reads (a.rep.f ↑x) D.plane v t) (hw : Reads (b.rep.f ↑y) E.plane w z) :
      Reads (p.f ↑(merge a.d b.d (x,y))) (Blocks.sum D E).plane (merge a.q b.q (v,w)) (t,z) :=
    (h x y).2 _ _ _ _ _ (ordered_sum D E) _ _ _ _ hv hw
  refine ⟨?_,read⟩
  intro x y
  constructor
  · intro hit
    have ne : ¬ (a.rep.f ↑x = (Target G a.r a.q a.labels.K).point ∨
        b.rep.f ↑y = (Target G b.r b.q b.labels.K).point) := by
      intro e
      change Hit (p.f ↑(Fin.append x y)) at hit
      rw [(h x y).1 e] at hit
      exact StructuredZeroCore.not_hit hit
    obtain ⟨P,v,t,hv⟩ := StructuredZeroCore.reads_exists a.ok (a.rep.f ↑x) (fun e => ne (.inl e))
    obtain ⟨Q,w,z,hw⟩ := StructuredZeroCore.reads_exists b.ok (b.rep.f ↑y) (fun e => ne (.inr e))
    obtain ⟨_,_,hz⟩ := hit
    have e := (StructuredZeroCore.reads_unique (read x y _ _ (taut P) (taut Q) v w t z hv hw) hz).2.1
    rw [(merge a.q b.q).map_eq_zero_iff,Prod.mk_eq_zero] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨⟨P,t,hv⟩,⟨Q,z,hw⟩⟩
  · rintro ⟨⟨P,t,hv⟩,⟨Q,z,hw⟩⟩
    have R := read x y _ _ (taut P) (taut Q) 0 0 t z hv hw
    rw [show merge a.q b.q (0,0) = 0 from (merge a.q b.q).map_zero] at R
    exact ⟨_,_,R⟩

theorem block_image (a : Stage G n X) (b : Stage G m Y) {p} (block : Block a b p)
    (ha : Even a.r) (hb : Even b.r) (ra : Regular a.rep) (rb : Regular b.rep)
    {c : Result41Spec.Classes G n X → Result41Spec.Classes G m Y → Result41Spec.Classes G (n+m) (X × Y)}
    (hc : Crosses c) (hd : a.d+b.d = n+m+(a.r+b.r)) (ok : Admissible G (a.r+b.r) (a.q+b.q)) :
    c (zeroSet (entry a)) (zeroSet (entry b)) = zeroSet (entry (X := TopCat.of (X × Y)) (n := n+m)
      ⟨pairLabels a.labels b.labels,a.i.prodMap b.i,a.r+b.r,a.q+b.q,a.d+b.d,hd,ok,p⟩) := by
  have h := from_block a b block
  obtain ⟨A,eA⟩ := StructuredZero.extraction G _ _ a.ok a.labels.K n a.d a.size a.rep ra
  obtain ⟨B,eB⟩ := StructuredZero.extraction G _ _ b.ok b.labels.K m b.d b.size b.rep rb
  have rA : Even A.r := eA.choose_spec.1.symm ▸ ha
  have rB : Even B.r := eB.choose_spec.1.symm ▸ hb
  let t : Stage G (n+m) (TopCat.of (X × Y)) :=
    ⟨pairLabels a.labels b.labels,a.i.prodMap b.i,a.r+b.r,a.q+b.q,a.d+b.d,hd,ok,p⟩
  have eval {n} {X : TopCat.{0}} (s : Stage G n X) (A : Cycle G n s.labels.K)
      (r : Regular s.rep) (e : Extracts s.rep A) :
      zeroSet (entry s) = cls (relabel s.i A) := value_eq s ⟨_,.refl _,r,e⟩
  rw [eval a A ra eA,eval b B rb eB]
  exact (cross_even hc (relabel a.i A) (relabel b.i B) rA rB).trans
    (eval t (Rectangle.product A B) (paired_regular h ra rb) (paired_extract h eA eB)).symm

end Multiplication

theorem operationLaw : Result44Spec.operationLaw := by
  intro G
  refine ⟨fun {_ _} => zeroSet,?_,?_,?_,?_⟩
  · intro n X s A r e
    exact value_eq s ⟨_,.refl _,r,e⟩
  · intro n X a ha x y w h
    exact Addition.pinch_sum ha h
  · intro n r q d X K i j h a f g
    exact Addition.common i j h a f g
  · intro n m X Y a b p h ha hb ra rb c hc hd ok
    exact Multiplication.block_image a b h ha hb ra rb hc hd ok

theorem collapseLaw : Result44Spec.collapseLaw := by
  intro G hg n
  constructor
  · intro K A hr
    exact NormalMap.collapse_exists A hg hr
  · intro X x
    obtain ⟨K,i,A,hr,he,hx⟩ := compact_labels x
    obtain ⟨f,hf⟩ := NormalMap.collapse_exists A hg hr
    exact ⟨K,i,A,f,hr,he,hx,hf⟩

section Correspondence

variable {G : StructureGroup} {n m r q d : ℕ} {X Y : TopCat.{0}} {K : Labels}

/-- A cycle need only carry a continuous family of normal isomorphisms.
Smooth it through such families before reading the derivative. -/
theorem zeroSet_collapse (hg : G ≠ .framed) (i : C(K.K,X)) (A : Cycle G n K.K)
    (hr : 0 < A.r) {f : Map G A.r A.q A.d K.K} (hf : Collapse A f) :
    zeroSet (entry (n := n) (X := X)
      ⟨K,i,A.r,A.q,A.d,A.size,⟨hg,A.fits,A.unitaryStage⟩,f⟩) = cls (relabel i A) := by
  obtain ⟨g,B,rg,H,e,eq⟩ := PTSmoothing.recovery A hg hr f hf
  let s : Stage G n X := ⟨K,i,A.r,A.q,A.d,A.size,⟨hg,A.fits,A.unitaryStage⟩,f⟩
  exact (value_eq s (A := B) ⟨g,H,rg,e⟩).trans (congrArg (Result41.push i) eq)

variable [T2Space X] [T2Space Y]

/-- Labeled collapse descended through stabilization and collared bordism. -/
def collapseMap (hg : G ≠ .framed) (n : ℕ) (X : TopCat.{0}) [T2Space X] :
    Result41Spec.Classes G n X → Stem G n X :=
  (PTForward.forward G hg n X).choose

theorem collapseMap_eq (hg : G ≠ .framed) (i : C(K.K,X)) (A : Cycle G n K.K)
    (hr : 0 < A.r) {f : Map G r q d K.K} (hf : Collapse A f)
    (hd : d = n+r) (ha : Admissible G r q) :
    collapseMap hg n X (cls (relabel i A)) = entry ⟨K,i,r,q,d,hd,ha,f⟩ := by
  obtain ⟨ed,er,eq,_⟩ := id hf
  subst ed er eq
  exact ((PTForward.forward G hg n X).choose_spec K i A hr).2 f hf

/-- The two inverse identities use positive rank after stabilization,
including when a given cycle or sphere map starts in rank zero. -/
def pontryaginThom (hg : G ≠ .framed) (n : ℕ) (X : TopCat.{0}) [T2Space X] :
    Result41Spec.Classes G n X ≃ Stem G n X where
  toFun := collapseMap hg n X
  invFun := zeroSet
  left_inv x := by
    obtain ⟨K,i,A,f,hr,_,rfl,hf⟩ := (collapseLaw G hg n).2 X x
    rw [collapseMap_eq hg i A hr hf A.size ⟨hg,A.fits,A.unitaryStage⟩]
    exact zeroSet_collapse hg i A hr hf
  right_inv y := by
    obtain ⟨s,A,hr,hf,rfl,e⟩ := positive_collapse y
    rw [← e]
    exact collapseMap_eq hg s.i A hr hf s.size s.ok

theorem pinch_total (hg : G ≠ .framed) (x y : Stem G n X) :
    ∃ z, Pinch x y z := by
  obtain ⟨K,i,r,q,d,h,a,j,f,g,rfl,rfl⟩ := PTOperations.common_stage hg x y
  exact Addition.common j i h a f g

theorem smash_product (hg : G ≠ .framed)
    {c : Result41Spec.Classes G n X → Result41Spec.Classes G m Y →
      Result41Spec.Classes G (n+m) (X × Y)} (hc : Crosses c)
    {x : Stem G n X} {y : Stem G m Y} {z} (h : Smash x y z) :
    c (zeroSet x) (zeroSet y) = zeroSet z := by
  obtain ⟨s,t,hs,ht,rs,rt,rfl,rfl,p,b,hd,a,rfl⟩ := PTOperations.smash_regular hg h
  exact Multiplication.block_image s t b hs ht rs rt hc hd a

/-- The graph of the pinch operation is independent of all choices of stage,
source coordinate and separated representatives. -/
theorem pinch_iff (hg : G ≠ .framed)
    {a : Result41Spec.Classes G n X → Result41Spec.Classes G n X →
      Result41Spec.Classes G n X} (ha : Adds a) {x y z : Stem G n X} :
    Pinch x y z ↔ a (zeroSet x) (zeroSet y) = zeroSet z := by
  refine ⟨Addition.pinch_sum ha,fun e => ?_⟩
  obtain ⟨w,hw⟩ := pinch_total hg x y
  have eq : w = z := (pontryaginThom hg n X).symm.injective
    ((Addition.pinch_sum ha hw).symm.trans e)
  exact eq ▸ hw

/-- Ordered block sum on the cofinal even stages computes the external
product for arbitrary representatives. -/
theorem smash_iff (hg : G ≠ .framed)
    {c : Result41Spec.Classes G n X → Result41Spec.Classes G m Y →
      Result41Spec.Classes G (n+m) (X × Y)} (hc : Crosses c)
    {x : Stem G n X} {y : Stem G m Y} {z} :
    Smash x y z ↔ c (zeroSet x) (zeroSet y) = zeroSet z := by
  refine ⟨smash_product hg hc,fun e => ?_⟩
  obtain ⟨w,hw⟩ := PTOperations.smash_total hg x y
  have eq : w = z := (pontryaginThom hg (n+m) (TopCat.of (X × Y))).symm.injective
    ((smash_product hg hc hw).symm.trans e)
  exact eq ▸ hw

theorem collapse_add (hg : G ≠ .framed)
    {a : Result41Spec.Classes G n X → Result41Spec.Classes G n X →
      Result41Spec.Classes G n X} (ha : Adds a) (x y : Result41Spec.Classes G n X) :
    Pinch (pontryaginThom hg n X x) (pontryaginThom hg n X y)
      (pontryaginThom hg n X (a x y)) := by
  apply (pinch_iff hg ha).mpr
  have h := (pontryaginThom hg n X).left_inv
  exact (congrArg₂ a (h x) (h y)).trans (h _).symm

theorem collapse_product (hg : G ≠ .framed)
    {c : Result41Spec.Classes G n X → Result41Spec.Classes G m Y →
      Result41Spec.Classes G (n+m) (X × Y)} (hc : Crosses c)
    (x : Result41Spec.Classes G n X) (y : Result41Spec.Classes G m Y) :
    Smash (pontryaginThom hg n X x) (pontryaginThom hg m Y y)
      (pontryaginThom hg (n+m) (TopCat.of (X × Y)) (c x y)) := by
  apply (smash_iff hg hc).mpr
  exact (congrArg₂ c ((pontryaginThom hg n X).left_inv x)
    ((pontryaginThom hg m Y).left_inv y)).trans
      ((pontryaginThom hg (n+m) (TopCat.of (X × Y))).left_inv _).symm

theorem correspondence : Result44Spec.correspondence := by
  intro G hg
  refine ⟨fun n X _ => pontryaginThom hg n X,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n X _ s A r e
    exact value_eq s ⟨_,.refl _,r,e⟩
  · intro n X _ K i A hr
    exact (PTForward.forward G hg n X).choose_spec K i A hr
  · intro n X Y _ _ u s p hp
    exact natural u s hp
  · intro n X _ A B C h
    obtain ⟨_,_,_,gp,ha,_⟩ := Result41.groupLaw G n X
    rw [← ha A B C h]
    exact collapse_add hg ha _ _
  · intro n m X Y _ _ A B C h
    obtain ⟨_,c,hc,_⟩ := Result41.productLaw G n m X Y
    rw [← hc A B C h]
    exact collapse_product hg hc _ _
  · intro n X _ x y z w hz hw
    obtain ⟨_,_,_,gp,ha,_⟩ := Result41.groupLaw G n X
    exact (pontryaginThom hg n X).symm.injective
      ((Addition.pinch_sum ha hz).symm.trans (Addition.pinch_sum ha hw))
  · intro n m X Y _ _ x y z w hz hw
    obtain ⟨_,c,hc,_⟩ := Result41.productLaw G n m X Y
    exact (pontryaginThom hg (n+m) (TopCat.of (X × Y))).symm.injective
      ((smash_product hg hc hz).symm.trans (smash_product hg hc hw))

end Correspondence

/-!
The product on finite representatives in the statement can also be read
directly in the additive colimit of homotopy groups. We give this version
below, with the finite inclusions and the cofinal ranks explicit.
-/
namespace Colimit
open P202.Cellular JointTopology.Homotopy
open JointGeometry.Spectra.Specs IndexGeometry.TOP05.Sequential
open PTStable ThomLevels

variable {G : StructureGroup} {n m : ℕ} {X Y : TopCat.{0}}

abbrev kSpace (X : TopCat.{0}) : TopCat.{0} := TopCat.of (HCG.K X)

abbrev kProduct (X Y : TopCat.{0}) := kSpace (TopCat.of (X × Y))

/-- The product in compactly generated spaces is CW for arbitrary CW factors. -/
@[instance_reducible] def productCW (X Y : TopCat.{0}) [cx : CWStructure X] [cy : CWStructure Y] :
    CWStructure (kProduct X Y) := by
  let F : Fin 2 → TopCat.{0} := ![X,Y]
  let V (i : Fin 2) := ↥(F i)
  let : ∀ i, CWStructure (V i) := by
    intro i
    cases i using Fin.cases
    · exact cx
    · rename_i j
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      exact cy
  let e : (∀ i, V i) ≃ₜ (X × Y) := Homeomorph.piFinTwo V
  let k : HCells.Box V ≃ₜ HCG.K (X × Y) :=
    { toEquiv := (HCG.forgetK (X := ∀ i, V i)).trans
        (e.toEquiv.trans (HCG.forgetK (X := X × Y)).symm)
      continuous_toFun := HCGMaps.liftContinuous (X := X × Y)
        (e.continuous.comp (HCGMaps.forgetContinuous (X := ∀ i, V i)))
      continuous_invFun := HCGMaps.liftContinuous (X := ∀ i, V i)
        (e.symm.continuous.comp (HCGMaps.forgetContinuous (X := X × Y))) }
  let q := HCells.disks.choose
  let cells := HCells.product V q HCells.disks.choose_spec.1
    (fun _ c => (HCells.ordering _ _ c.property).some)
  let : CWStructure (HCells.Box V) := cells.choose
  exact (HCWCylinder.transfer k).choose

def forget (X : TopCat.{0}) : C(kSpace X,X) :=
  ⟨HCG.forgetK (X := X),HCGMaps.forgetContinuous (X := X)⟩

def liftStage (s : Stage G n X) : Stage G n (kSpace X) :=
  { s with i := ⟨_,HCGMaps.liftContinuous (X := X) s.i.continuous⟩ }

def liftStem : Stem G n X → Stem G n (kSpace X) :=
  Quot.lift (fun s => entry (liftStage s)) (by
    intro s t h
    apply Quot.sound
    cases h with
    | path p => exact .path p
    | susp l r p => exact .susp l r p
    | inc l r p => exact .inc l r p
    | @label K L i r q d h a f g v R p =>
      exact .label (i := ⟨_,HCGMaps.liftContinuous (X := X) i.continuous⟩) v R p)

theorem lift_forget (x : Stem G n (kSpace X)) : liftStem (post (forget X) x) = x :=
  Quot.inductionOn x fun _ => rfl

/-- Labels from a closed manifold lift without any change of their values. -/
def liftCycle (D : Cycle G n X) : Cycle G n (kSpace X) :=
  let := D.closed.1
  { D with label := ⟨_,HCGMaps.liftContinuous (X := X) D.label.continuous⟩ }

theorem collapse_natural (hg : G ≠ .framed) [T2Space X] [T2Space Y]
    (u : C(X,Y)) (x : Result41Spec.Classes G n X) :
    post u (pontryaginThom hg n X x) = pontryaginThom hg n Y (Result41.push u x) := by
  apply (pontryaginThom hg n Y).symm.injective
  refine (zeroSet_post u _).trans ?_
  exact (congrArg (Result41.push u) ((pontryaginThom hg n X).left_inv x)).trans
    ((pontryaginThom hg n Y).left_inv _).symm

theorem collapse_lift (hg : G ≠ .framed) [T2Space X] [T2Space (kSpace X)]
    (D : Cycle G n X) :
    liftStem (pontryaginThom hg n X (cls D)) = pontryaginThom hg n (kSpace X) (cls (liftCycle D)) :=
  (congrArg liftStem (collapse_natural hg (forget X) (cls (liftCycle D))).symm).trans
    (lift_forget _)

end Colimit

namespace Colimit
open P202.Cellular JointGeometry.Spectra.Specs IndexGeometry.TOP05.Sequential
open PTStable ThomLevels ThomRingSpec NormalTransport.Stages

variable {G : StructureGroup} {E : SequentialSpectrum.{0}}

/-- Identify the inclusion into the sequential spectrum. For MO it first
converts disk coordinates to full vector coordinates. For MU the index
counts real coordinates, including both members of each complex pair. -/
inductive TowerMaps : {G : StructureGroup} → {E : SequentialSpectrum.{0}} →
    Inclusions G E → Prop where
  | ordinary (A : Otower) (d) (h : A.finiteReduction) (step : RealShifts A d) :
      TowerMaps (oMaps (E := ⟨⟨A.level,d⟩,A.cg⟩) A (fun _ => rfl))
  | oriented (A : SOtower) (d) (h : A.finiteReduction) (step : RealShifts A d) :
      TowerMaps (soMaps (E := ⟨⟨A.level,d⟩,A.cg⟩) A (fun _ => rfl))
  | complex (A : Utower) (d) (h : A.finiteReduction) (step : ComplexShifts A d)
      (E : SequentialSpectrum.{0}) (e : interleaves A.level d E) :
      TowerMaps (uMaps (E := E) A (fun k => (e k).1))

theorem towers (G : StructureGroup) (hg : G ≠ .framed) :
    ∃ (E : SequentialSpectrum.{0}) (J : Inclusions G E), Model G E ∧ TowerMaps J := by
  obtain ⟨E,h⟩ := PTStable.models G hg
  cases G with
  | framed => contradiction
  | O =>
    obtain ⟨A,R,d,f,b,c,_,a⟩ := h
    exact ⟨_,_,⟨A,R,d,f,b,c,rfl,a⟩,.ordinary A d f ⟨R,b,c,a⟩⟩
  | SO =>
    obtain ⟨A,R,d,f,b,c,_,a⟩ := h
    exact ⟨_,_,⟨A,R,d,f,b,c,rfl,a⟩,.oriented A d f ⟨R,b,c,a⟩⟩
  | U =>
    obtain ⟨A,R,d,f,b,c,e,a⟩ := id h
    exact ⟨E,_,h,.complex A d f ⟨R,b,c,a⟩ E e⟩

/-- Keep track of which map of colimits is used, so that a product at a
finite stage can be evaluated in exactly the same coordinates. -/
theorem TowerMaps.compare {J : Inclusions G E} (h : TowerMaps J) (he : Model G E) :
    ∃ H : Compatible J, ∀ n (X : TopCat.{0}) [CWStructure X],
      Function.Bijective (induced (n := n) (X := X) J H) := by
  suffices a : Covers J ∧ (∀ r q b, Function.Injective (J r q b).hom) ∧
      ChartExtension J ∧ PositiveComparison J by
    obtain ⟨cov,inj,inc,step⟩ := a
    let P : PTStable.Presentation G := ⟨E,he,J,cov,inj,extends_of_chart J inc⟩
    have cube : CubeSuspension J := cube_of_positive J step
    have sus : SuspensionLaw J := suspension_of_cube J cube
    exact ⟨descends J P.ext sus,fun n X _ => PTStable.bijective J _
      (finite_levels P sus (high_of_cube J cube) n X).some⟩
  cases h with
  | ordinary A d red shift =>
    let F : SequentialSpectrum.{0} := ⟨⟨A.level,d⟩,A.cg⟩
    let e : ∀ r, F.obj.stage r = A.level r := fun _ => rfl
    obtain ⟨R,_,_,step⟩ := shift
    refine ⟨fun r _ => oCaptures A red e r,
      fun r q _ => ((A.U r).emb q).injective.comp (diskEquiv A r q).injective,
      o_chart A e,positive_real _ (by simp) ?_⟩
    exact real_line d R step (o_shift R) (by simp [CanAdd]) (diskMap A)
      (oMaps A e) (fun _ _ _ _ => rfl) (fun _ _ => o_enlarges A e)
  | oriented A d red shift =>
    let F : SequentialSpectrum.{0} := ⟨⟨A.level,d⟩,A.cg⟩
    let e : ∀ r, F.obj.stage r = A.level r := fun _ => rfl
    obtain ⟨R,_,_,step⟩ := shift
    refine ⟨fun r _ => soCaptures A red e r,fun r q _ => ((A.U r).emb q).injective,
      so_chart A e,positive_real _ (by simp) ?_⟩
    exact real_line d R step (so_shift R) (by simp [CanAdd]) (fun _ _ => BasedMap.id _)
      (soMaps A e) (fun _ _ _ _ => rfl) (fun _ _ => so_enlarges A e)
  | complex A d red shift F h =>
    let e : ∀ k, E.obj.stage (2*k) = A.level k := fun k => (h k).1
    refine ⟨?_,fun r q _ => (moveBased_inj _).comp ((A.U (r/2)).emb (q/2)).injective,
      u_chart A e,positive_complex _ (complex_line A d shift h)⟩
    intro r hr
    obtain ⟨k,hk⟩ := (hr rfl).two_dvd
    rw [hk]
    exact uCaptures A red e k

end Colimit

namespace Colimit
open P202.Cellular JointGeometry.Spectra.Specs IndexGeometry.TOP05.Sequential
open PTStable

variable {G : StructureGroup} {n m : ℕ} {X Y : TopCat.{0}}

structure ThomModel (G : StructureGroup) where
  E : SequentialSpectrum.{0}
  J : Inclusions G E
  model : Model G E
  tower : TowerMaps J

def thomModel (hg : G ≠ .framed) : ThomModel G :=
  let a := towers G hg
  ⟨a.choose,a.choose_spec.choose,a.choose_spec.choose_spec.1,a.choose_spec.choose_spec.2⟩

namespace ThomModel

variable (A : ThomModel G)

include A in
lemma nonframed : G ≠ .framed := by
  intro h
  subst G
  exact A.model

def evaluate (n : ℕ) (X : TopCat.{0}) [CWStructure X] :
    Stem G n X ≃ stablePi (spectrum A.E X) n :=
  Equiv.ofBijective _ ((A.tower.compare A.model).choose_spec n X)

/-- The map to the actual stable group, with its sign fixed by the order
of the suspension coordinates. -/
def iso (n : ℕ) (X : TopCat.{0}) [CWStructure X] :
    Result41Spec.Classes G n X ≃ stablePi (spectrum A.E X) n :=
  (pontryaginThom A.nonframed n X).trans (A.evaluate n X)

variable [CWStructure X] [CWStructure Y]

lemma evaluate_entry (s : Stage G n X) :
    A.evaluate n X (entry s) = corrected A.J s := rfl

lemma iso_collapse {K : Labels} (i : C(K.K,X)) (D : Cycle G n K.K) (hr : 0 < D.r)
    {f : Map G D.r D.q D.d K.K} (hf : Collapse D f) :
    A.iso n X (cls (relabel i D)) = corrected A.J (n := n) (X := X)
      ⟨K,i,D.r,D.q,D.d,D.size,⟨A.nonframed,D.fits,D.unitaryStage⟩,f⟩ :=
  congrArg (A.evaluate n X) (collapseMap_eq A.nonframed i D hr hf D.size _)

lemma iso_extract (s : Stage G n X) (D : Cycle G n s.labels.K)
    (hr : Regular s.rep) (he : Extracts s.rep D) :
    (A.iso n X).symm (corrected A.J s) = cls (relabel s.i D) := by
  rw [← A.evaluate_entry]
  exact (congrArg zeroSet ((A.evaluate n X).symm_apply_apply (entry s))).trans
    (value_eq s ⟨_,.refl _,hr,he⟩)

lemma evaluate_pinch {x y z : Stem G n X} (h : Pinch x y z) :
    A.evaluate n X z = A.evaluate n X x + A.evaluate n X y := by
  obtain ⟨K,i,r,q,d,hd,a,j,f,g,p,rfl,rfl,rfl,hp⟩ := h
  rw [A.evaluate_entry,A.evaluate_entry,A.evaluate_entry]
  simp only [corrected,stage_pinch A.J K i hd a j f g p hp]
  split
  · rfl
  · exact neg_add _ _

theorem additive {a : Result41Spec.Classes G n X → Result41Spec.Classes G n X →
    Result41Spec.Classes G n X} (ha : Adds a) (x y : Result41Spec.Classes G n X) :
    A.iso n X (a x y) = A.iso n X x + A.iso n X y :=
  A.evaluate_pinch (collapse_add A.nonframed ha x y)

/-- Any group law realizing disjoint union gives the same additive equivalence. -/
def addEquiv (n : ℕ) (X : TopCat.{0}) [CWStructure X] [AddCommGroup (Result41Spec.Classes G n X)]
    (ha : Adds (g := G) (n := n) (X := X) (· + ·)) :
    Result41Spec.Classes G n X ≃+ stablePi (spectrum A.E X) n :=
  { A.iso n X with map_add' := A.additive ha }

lemma evaluate_post (u : C(X,Y)) (s : Stem G n X) :
    (stablePiFunctor n).map (labels A.E u) (A.evaluate n X s) = A.evaluate n Y (post u s) := by
  induction s using Quot.inductionOn with
  | _ s =>
    change (stablePiFunctor n).map (labels A.E u) (corrected A.J s) =
      corrected A.J (s.post u)
    have h := post_value A.J u s
    by_cases e : Even (s.r/2)
    · simpa only [corrected,Stage.post,e,ite_true] using h
    · simp only [corrected,Stage.post,e,ite_false]
      exact (map_neg ((stablePiFunctor n).map (labels A.E u)).hom _).trans
        (congrArg Neg.neg h)

theorem natural (u : C(X,Y)) (x : Result41Spec.Classes G n X) :
    (stablePiFunctor n).map (labels A.E u) (A.iso n X x) =
      A.iso n Y (Result41.push u x) :=
  (A.evaluate_post u (pontryaginThom A.nonframed n X x)).trans
    (congrArg (A.evaluate n Y) (collapse_natural A.nonframed u x))

open CategoryTheory in
/-- The tensor spectrum computes the derived smash with the suspension
spectrum of the labeled space. Its structure maps are determined on generators. -/
theorem derived (P : TheoriesSpec.Presentation.{0}) (n : ℕ) (X : TopCat.{0}) [CWStructure X] :
    Nonempty (TheoriesSpec.homology P A.E n X (ThomLabels.plusCG X) ≅
      stablePi (spectrum A.E X) n) := by
  obtain ⟨_,h⟩ := ThomLabels.comparison X
  obtain ⟨d,hd,k⟩ := h A.E
  have e : d = steps A.E X := by
    funext r
    apply BasedMap.ext
    intro z
    obtain ⟨⟨t,w⟩,rfl⟩ := Quot.exists_rep z
    obtain ⟨⟨a,x⟩,rfl⟩ := Quot.exists_rep w
    exact (hd r t a x).trans (labeled A.E X r t a x).symm
  subst d
  exact k P n

open CategoryTheory in
/-- In any presentation of the derived smash, the additive equivalence
identifies with labeled collapse under the tensor comparison. -/
theorem homologyIso (P : TheoriesSpec.Presentation.{0}) (n : ℕ) (X : TopCat.{0})
    [CWStructure X] :
    ∃ g : AddCommGroup (Result41Spec.Classes G n X),
      letI := g
      Adds (g := G) (n := n) (X := X) (· + ·) ∧
      ∃ (c : Result41Spec.Classes G n X ≃+ TheoriesSpec.homology P A.E n X (ThomLabels.plusCG X))
        (e : TheoriesSpec.homology P A.E n X (ThomLabels.plusCG X) ≅ stablePi (spectrum A.E X) n),
        ∀ x, e.hom (c x) = A.iso n X x := by
  obtain ⟨_,_,_,g,ha,_⟩ := Result41.groupLaw G n X
  let := g
  obtain ⟨e⟩ := A.derived P n X
  refine ⟨g,ha,(A.addEquiv n X ha).trans e.addCommGroupIsoToAddEquiv.symm,e,fun x => ?_⟩
  exact e.addCommGroupIsoToAddEquiv.apply_symm_apply (A.iso n X x)

end ThomModel
end Colimit

namespace Colimit
open P202.Cellular JointGeometry.Spectra.Specs IndexGeometry.TOP05.Sequential
open PTStable PTOperations
attribute [local instance] productCW

variable {G : StructureGroup} {E : SequentialSpectrum.{0}} {n m : ℕ} {X Y : TopCat.{0}}

lemma forget_lift (x : Stem G n X) : post (forget X) (liftStem x) = x :=
  Quot.inductionOn x fun _ => rfl

def productStage (s : Stage G n X) (t : Stage G m Y) (p : ProductMap s t) :
    Stage G (n+m) (TopCat.of (X × Y)) :=
  ⟨pairLabels s.labels t.labels,s.i.prodMap t.i,s.r+t.r,s.q+t.q,s.d+t.d,
    by rw [s.size,t.size]; omega,add_ok s.ok t.ok,p⟩

/-- Work on the cofinal subsystem where the order of suspension coordinates
has positive sign. This also makes the interchange of normal and tangent
coordinates even for every degree of the second factor. -/
lemma fourStage (x : Stem G n X) :
    ∃ s : Stage G n X, 4 ∣ s.r ∧ entry s = x := by
  obtain ⟨s,rfl⟩ := Quot.exists_rep x
  have a : Admissible G (4*(s.r+1)) (4*(s.q+1)) :=
    ⟨s.ok.1,by have := s.ok.2.1; omega,fun _ =>
      ⟨by rw [Nat.even_iff]; omega,by rw [Nat.even_iff]; omega⟩⟩
  obtain ⟨f,e⟩ := raiseStage s.i s.size s.ok s.rep a (by omega)
    (by have := s.ok.2.1; omega)
  exact ⟨⟨s.labels,s.i,_,_,_,rfl,a,f⟩,dvd_mul_right _ _,e⟩

lemma block_exists (s : Stage G n X) (t : Stage G m Y) :
    ∃ p : ProductMap s t, Block s t p := by
  obtain ⟨D⟩ := pairing s.ok t.ok s.labels t.labels
  obtain ⟨p,_,h,_⟩ := paired_path D (f := s.rep) (f' := s.rep)
    (g := t.rep) (g' := t.rep) (.refl _) (.refl _)
  exact ⟨p,block_of_eq s t D p h⟩

variable [CWStructure X] [CWStructure Y]

/-- External product in the sequential Thom model. Evaluate the two sphere
maps and their ordered block sum in the additive colimits. The inputs and
output here are actual stable homotopy classes. No bordism class enters
this definition. -/
def External (J : Inclusions G E) (x : stablePi (spectrum E X) n)
    (y : stablePi (spectrum E Y) m) (z : stablePi (spectrum E (kProduct X Y)) (n+m : ℕ)) : Prop :=
  ∃ (s : Stage G n X) (t : Stage G m Y) (p : ProductMap s t),
    4 ∣ s.r ∧ 4 ∣ t.r ∧ Block s t p ∧
    stageValue J s = x ∧ stageValue J t = y ∧
    stageValue J (liftStage (productStage s t p)) = z

namespace ThomModel
variable (A : ThomModel G)

lemma four_value (s : Stage G n X) (h : 4 ∣ s.r) :
    A.evaluate n X (entry s) = stageValue A.J s := by
  have e : Even (s.r/2) := by rw [Nat.even_iff]; omega
  rw [A.evaluate_entry,corrected,ite_eq_left e]

lemma external_iff (x : Stem G n X) (y : Stem G m Y) (z : Stem G (n+m) (kProduct X Y)) :
    External A.J (A.evaluate n X x) (A.evaluate m Y y) (A.evaluate (n+m) (kProduct X Y) z) ↔
    Smash x y (post (forget (TopCat.of (X × Y))) z) := by
  constructor
  · rintro ⟨s,t,p,hs,ht,hp,ex,ey,ez⟩
    have hw : 4 ∣ (liftStage (productStage s t p)).r := dvd_add hs ht
    have eq : entry (liftStage (productStage s t p)) = z :=
      (A.evaluate _ _).injective ((A.four_value _ hw).trans ez)
    refine ⟨s,t,by rw [Nat.even_iff]; omega,by rw [Nat.even_iff]; omega,
      (A.evaluate _ _).injective ((A.four_value _ hs).trans ex),
      (A.evaluate _ _).injective ((A.four_value _ ht).trans ey),
      p,hp,(productStage s t p).size,add_ok s.ok t.ok,?_⟩
    rw [← eq]
    rfl
  · intro h
    obtain ⟨s,hs,rfl⟩ := fourStage x
    obtain ⟨t,ht,rfl⟩ := fourStage y
    obtain ⟨p,hp⟩ := block_exists s t
    let w := productStage s t p
    have hw : Smash (entry s) (entry t) (entry w) :=
      ⟨s,t,by rw [Nat.even_iff]; omega,by rw [Nat.even_iff]; omega,rfl,rfl,
        p,hp,w.size,w.ok,rfl⟩
    obtain ⟨_,c,hc,_⟩ := Result41.productLaw G n m X Y
    have eq : entry w = post (forget (TopCat.of (X × Y))) z :=
      (pontryaginThom A.nonframed _ _).symm.injective
        ((smash_product A.nonframed hc hw).symm.trans (smash_product A.nonframed hc h))
    have ez : entry (liftStage w) = z := (congrArg liftStem eq).trans (lift_forget z)
    exact ⟨s,t,p,hs,ht,hp,(A.four_value s hs).symm,(A.four_value t ht).symm,
      (A.four_value (liftStage w) (dvd_add hs ht)).symm.trans (congrArg (A.evaluate _ _) ez)⟩

theorem external_unique (x : stablePi (spectrum A.E X) n) (y : stablePi (spectrum A.E Y) m) :
    ∃! z, External A.J x y z := by
  obtain ⟨a,rfl⟩ := (A.evaluate n X).surjective x
  obtain ⟨b,rfl⟩ := (A.evaluate m Y).surjective y
  obtain ⟨w,hw⟩ := smash_total A.nonframed a b
  refine ⟨A.evaluate (n+m) (kProduct X Y) (liftStem w),?_,?_⟩
  · apply (A.external_iff a b (liftStem w)).mpr
    rw [forget_lift]
    exact hw
  · intro z hz
    obtain ⟨v,rfl⟩ := (A.evaluate (n+m) (kProduct X Y)).surjective z
    obtain ⟨_,c,hc,_⟩ := Result41.productLaw G n m X Y
    have hv := (A.external_iff a b v).mp hz
    have eq : post (forget (TopCat.of (X × Y))) v = w :=
      (pontryaginThom A.nonframed _ _).symm.injective
        ((smash_product A.nonframed hc hv).symm.trans (smash_product A.nonframed hc hw))
    exact congrArg (A.evaluate _ _) ((lift_forget v).symm.trans (congrArg liftStem eq))

def external (x : stablePi (spectrum A.E X) n) (y : stablePi (spectrum A.E Y) m) :
    stablePi (spectrum A.E (kProduct X Y)) (n+m : ℕ) :=
  (A.external_unique x y).choose

/-- Any even representatives, including those outside the subsystem of
multiples of four, compute this product with the usual coordinate signs. -/
theorem external_block (s : Stage G n X) (t : Stage G m Y)
    (p : ProductMap s t) (hs : Even s.r) (ht : Even t.r) (hp : Block s t p) :
    A.external (corrected A.J s) (corrected A.J t) =
      corrected A.J (liftStage (productStage s t p)) := by
  apply (A.external_unique _ _).unique (A.external_unique _ _).choose_spec.1
  apply (A.external_iff (entry s) (entry t) (liftStem (entry (productStage s t p)))).mpr
  rw [forget_lift]
  exact ⟨s,t,hs,ht,rfl,rfl,p,hp,(productStage s t p).size,add_ok s.ok t.ok,rfl⟩

/-- For every cartesian product of cycles the same isomorphism that computes
the labeled collapse and disjoint union computes the external stable product. -/
theorem product {B : Cycle G n X} {C : Cycle G m Y} {D : Cycle G (n+m) (X × Y)}
    (h : Product B C D) :
    A.external (A.iso n X (cls B)) (A.iso m Y (cls C)) =
      A.iso (n+m) (kProduct X Y) (cls (liftCycle (X := TopCat.of (X × Y)) D)) := by
  apply (A.external_unique _ _).unique (A.external_unique _ _).choose_spec.1
  obtain ⟨_,c,hc,_⟩ := Result41.productLaw G n m X Y
  apply (A.external_iff _ _ _).mpr
  rw [← collapse_lift A.nonframed (X := TopCat.of (X × Y)) D,forget_lift,← hc B C D h]
  exact collapse_product A.nonframed hc (cls B) (cls C)

end ThomModel

/-- Use the same finite inclusions as in the external product formula. -/
theorem comparison : Result44Spec.stableComparison := by
  intro G hg
  let A := thomModel hg
  refine ⟨A.E,A.model,steps A.E,A.evaluate,labeled A.E,?_,?_⟩
  · intro n X _ x y z h
    exact A.evaluate_pinch h
  · intro X Y _ _ u
    exact ⟨labels A.E u,labels_apply A.E u,fun n s => A.evaluate_post u (entry s)⟩

end Colimit

namespace Colimit
open PTStable ThomLevels ThomRingSpec JointGeometry.Spectra.Specs
open IndexGeometry.TOP05.Sequential JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass StructuredPerturbation StructuredZeroCore
open NormalTransport.Stages
set_option maxHeartbeats 1000000
variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame F r N × Std F r → T r N} {A : Tower F T ev}
  {k l N M L r s q p : ℕ} {E : SequentialSpectrum.{0}}

/-- Place the two frames in consecutive blocks. -/
def adjacent (a : Frame F k N) (b : Frame F l M) :=
  blockFrame (Function.Embedding.refl _) a b

lemma adjacent_eval (a : Frame F k N) (b : Frame F l M) (x : Std F k) (y : Std F l) :
    truncOp (adjacent a b) (Fin.append x y) =
      Fin.append (truncOp a x) (truncOp b y) := by
  funext j
  apply (blockFrame_spec (Function.Embedding.refl _) a b x y j).trans
  exact (Function.Embedding.refl (Fin (N+M))).injective.extend_apply _ _ j

lemma joined_eq {i : Fin (N+M) ↪ Fin L} {a : Frame F k N} {b : Frame F l M}
    {c d : Frame F (k+l) L} (h : ThomLevels.joined i a b c) (e : ThomLevels.joined i a b d) :
    c = d := by
  have eq (x : Std F (k+l)) : c.eval x = d.eval x := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (appendEquiv (K := F) (r := k) (s := l)).surjective x
    funext j
    by_cases hj : j < L
    · exact (h u v ⟨j,hj⟩).trans (e u v ⟨j,hj⟩).symm
    · rw [ThomRing.outside c _ (by omega),ThomRing.outside d _ (by omega)]
  exact Charts.columns_injective (funext fun _ => eq _)

/-- Characterize a representative of the multiplication on finite stages by
the formula on vector coordinates. Infinity maps to the basepoint. -/
def OnBlocks (J : Inclusions G E) (a : Admissible G r q) (b : Admissible G s p)
    (g : BasedMap (smash (stage G r q) (stage G s p)) (E.obj.stage (r+s))) : Prop :=
  ∀ (P : Grass G r q) (Q : Grass G s p) v w z t,
    v ∈ P.space → w ∈ Q.space → Chart P v z → Chart Q w t →
    ∃ u, Chart (PTOperations.joined P Q).plane (Fin.append v w) u ∧
      J _ _ (PTOperations.add_ok a b) u =
        g (pairClass (X := stage G r q) (Y := stage G s p) z t)

lemma has_chart (a : Admissible G r q) {z : stage G r q} (hz : z ≠ (stage G r q).point) :
    ∃ (P : Grass G r q) (v : V q), v ∈ P.space ∧ Chart P v z := by
  cases G with
  | framed => exact (a.1 rfl).elim
  | O => exact real_read z hz
  | SO => exact oriented_read z hz
  | U => exact complex_read (a.2.2 rfl).1 (a.2.2 rfl).2 z hz

/-- Restrict the multiplication from 4.3 to the two given finite stages.
The homotopy moves its ambient coordinate blocks into consecutive positions. -/
def RingFormula (J : Inclusions G E) (a : Admissible G r q) (b : Admissible G s p)
    (R : ThomRingSpec.Ring A) (i : BasedMap (stage G r q) (compactify (T k N)))
    (j : BasedMap (stage G s p) (compactify (T l M)))
    (out : BasedMap (A.level (k+l)) (E.obj.stage (r+s))) : Prop :=
  let D := smash (stage G r q) (stage G s p)
  ∃ f g : BasedMap D (E.obj.stage (r+s)), f.hom.HomotopicRel g.hom {D.point} ∧
    (∀ z t, f (pairClass (X := stage G r q) (Y := stage G s p) z t) =
        out (R.mul k l (towerMap A k N (i z)) (towerMap A l M (j t)))) ∧
    OnBlocks J a b g

theorem ringFormula (J : Inclusions G E) (a : Admissible G r q) (b : Admissible G s p)
    (R : ThomRingSpec.Ring A) (h : A.blocks)
    (i : BasedMap (stage G r q) (compactify (T k N)))
    (j : BasedMap (stage G s p) (compactify (T l M)))
    (out : BasedMap (A.level (k+l)) (E.obj.stage (r+s)))
    (step : ∀ (P : Grass G r q) (Q : Grass G s p) v w z t,
      v ∈ P.space → w ∈ Q.space → Chart P v z → Chart Q w t →
      ∃ (c : Frame F k N) (d : Frame F l M), ∃ x y u,
        i z = OnePoint.some (ev k N (c,x)) ∧ j t = OnePoint.some (ev l M (d,y)) ∧
        Chart (PTOperations.joined P Q).plane (Fin.append v w) u ∧
        J _ _ (PTOperations.add_ok a b) u = out (A.rep (adjacent c d) (Fin.append x y))) :
    RingFormula J a b R i j out := by
  obtain ⟨f,hf,H⟩ := h k l N M
  obtain ⟨L,m,hm⟩ := R.product k l N M
  let e := Function.Embedding.refl (Fin (N+M))
  let D := ThomLabels.smashMap i j
  refine ⟨out.comp ((f L m).comp D),out.comp ((f (N+M) e).comp D),
    (ThomRing.pre (f := f L m) (g := f _ e) (H L _ m e) D).comp_continuousMap out.hom,?_,?_⟩
  · intro z t
    by_cases ez : z = (stage G r q).point
    · have hb : pairClass (X := stage G r q) (Y := stage G s p) z t =
          (smash (stage G r q) (stage G s p)).point := Quot.sound ⟨.inl ez,.inl rfl⟩
      rw [hb,BasedMap.point_eq,ez,i.point_eq,BasedMap.point_eq]
      exact ((congrArg out.hom (R.left k l _)).trans out.point_eq).symm
    by_cases et : t = (stage G s p).point
    · have hb : pairClass (X := stage G r q) (Y := stage G s p) z t =
          (smash (stage G r q) (stage G s p)).point := Quot.sound ⟨.inr et,.inl rfl⟩
      rw [hb,BasedMap.point_eq,et,j.point_eq,BasedMap.point_eq]
      exact ((congrArg out.hom (R.right k l _)).trans out.point_eq).symm
    obtain ⟨P,v,hv,hz⟩ := has_chart a ez
    obtain ⟨Q,w,hw,ht⟩ := has_chart b et
    obtain ⟨c,d,x,y,_,hi,hj,_⟩ := step P Q v w z t hv hw hz ht
    obtain ⟨c₁,h₁,e₁⟩ := hf L m c d
    obtain ⟨c₂,h₂,e₂⟩ := hm c d
    apply congrArg out.hom
    change f L m (pairClass (X := compactify (T k N)) (Y := compactify (T l M)) (i z) (j t)) = _
    rw [hi,hj,e₁,joined_eq h₁ h₂]
    exact (e₂ x y).symm
  · intro P Q v w z t hv hw hz ht
    obtain ⟨c,d,x,y,u,hi,hj,hu,he⟩ := step P Q v w z t hv hw hz ht
    obtain ⟨c₁,h₁,e₁⟩ := hf _ e c d
    refine ⟨u,hu,he.trans (congrArg out.hom ?_)⟩
    change _ = f _ e (pairClass (X := compactify (T k N)) (Y := compactify (T l M)) (i z) (j t))
    rw [hi,hj,e₁,joined_eq h₁ (blockFrame_spec e c d)]
    rfl

open Result41.Blocks (both frame frame_l frame_r)

/-- The basis used on the sum has the product orientation, including
the case where either basis is empty. -/
theorem so_ring (A : SOtower) (R : ThomRingSpec.Ring A) (h : A.blocks)
    (e : ∀ r, E.obj.stage r = A.level r)
    (a : Admissible .SO r q) (b : Admissible .SO s p) :
    RingFormula (soMaps A e) a b R (k := r) (l := s) (N := q) (M := p)
      (BasedMap.id _) (BasedMap.id _) (moveBased (e _).symm) := by
  apply ringFormula _ _ _ _ h
  intro P Q v w z t _ _ hz ht
  obtain ⟨c,x,B,rfl,hc,hB,hv⟩ := hz
  obtain ⟨d,y,C,rfl,hd,hC,hw⟩ := ht
  let u := adjacent c d
  let m := Fin.append x y
  refine ⟨c,d,x,y,OnePoint.some (evaluateOriented (u,m)),rfl,rfl,
    ⟨u,m,frame B C,rfl,?_,?_,?_⟩,rfl⟩
  · intro j i
    change (frame B C j).val i = truncOp (adjacent c d) (Pi.single j 1) i
    cases j using Fin.addCases with
    | left j =>
      have hj : (Pi.single (Fin.castAdd s j) 1 : V (r+s)) =
          Fin.append (Pi.single j 1) (0 : V s) := by
        funext i
        cases i using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff]
        omega
      rw [frame_l,hj,adjacent_eval,map_zero,
        show (B j).val = truncOp c (Pi.single j 1) from funext (hc j)]
    | right j =>
      have hj : (Pi.single (Fin.natAdd r j) 1 : V (r+s)) =
          Fin.append (0 : V r) (Pi.single j 1) := by
        funext i
        cases i using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff]
        omega
      rw [frame_r,hj,adjacent_eval,map_zero,
        show (C j).val = truncOp d (Pi.single j 1) from funext (hd j)]
  · have hpos := Result41.Blocks.sign (selfDatum P) (selfDatum Q) B C
    rw [PTOperations.self_sign,PTOperations.self_sign,hB,hC,one_mul] at hpos
    unfold orient at hpos
    erw [Result41.Blocks.iso_frame] at hpos
    rw [show B.map (selfDatum P).iso = B by ext; rfl,
        show C.map (selfDatum Q).iso = C by ext; rfl] at hpos
    exact hpos
  · intro i
    rw [show v = truncOp c x from funext hv,show w = truncOp d y from funext hw]
    exact congrFun (adjacent_eval c d x y).symm i

lemma sum_range {P : Submodule ℝ (V q)} {Q : Submodule ℝ (V p)}
    {f : Std F k → V q} {g : Std F l → V p} {h : Std F (k+l) → V (q+p)}
    (hf : (P : Set (V q)) = range f) (hg : (Q : Set (V p)) = range g)
    (he : ∀ x y, h (Fin.append x y) = Fin.append (f x) (g y)) :
    (both P Q : Set (V (q+p))) = range h := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,e⟩ := (Result41.Blocks.pair P Q).surjective ⟨z,hz⟩
    have hx : x.val ∈ range f := hf ▸ (show x.val ∈ (P : Set (V q)) from x.property)
    have hy : y.val ∈ range g := hg ▸ (show y.val ∈ (Q : Set (V p)) from y.property)
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨Fin.append a b,?_⟩
    rw [he,ha,hb]
    exact congrArg Subtype.val e
  · rintro ⟨u,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := F) (r := k) (s := l)).surjective u
    change h (Fin.append x y) ∈ _
    rw [he]
    have hx : f x ∈ (P : Set _) := by rw [hf]; exact mem_range_self x
    have hy : g y ∈ (Q : Set _) := by rw [hg]; exact mem_range_self y
    exact (Result41.Blocks.pair P Q (⟨_,hx⟩,⟨_,hy⟩)).property

open JointGeometry.UniversalBundle hiding onSphere

lemma disk_frame (A : Otower) {P : Grass .O r q} {v : V q} {z : stage .O r q}
    (hv : v ∈ P.space) (h : Chart P v z) :
    ∃ (c : Frame ℝ r q) (x : V r), diskMap A r q z = OnePoint.some (evaluate (c,x)) ∧
      (P.space : Set (V q)) = range (truncOp c) ∧ v = truncOp c x := by
  obtain ⟨d,_,rfl,e,eq⟩ := h
  rw [e] at hv
  let y : RealTotal r q := ⟨(d.val.val.1,v),(memPlane _ _).mp hv⟩
  obtain ⟨⟨c,x⟩,hc⟩ := matrixEval_surj y
  refine ⟨c,x,?_,?_,congrArg (fun z => z.val.2) hc.symm⟩
  · rw [show d = shrinkReal y from Subtype.ext (Subtype.ext (Prod.ext rfl eq)),
      ← hc,disk_eval]
  · have ep : P.space = plane (matrixBase c) :=
      e.trans (congrArg (fun z : RealTotal r q => plane z.val.1) hc.symm)
    rw [ep,matrix_plane]
    rfl

theorem o_ring (A : Otower) (R : ThomRingSpec.Ring A) (h : A.blocks)
    (e : ∀ r, E.obj.stage r = A.level r)
    (a : Admissible .O r q) (b : Admissible .O s p) :
    RingFormula (oMaps A e) a b R (k := r) (l := s) (N := q) (M := p)
      (diskMap A r q) (diskMap A s p) (moveBased (e _).symm) := by
  apply ringFormula _ _ _ _ h
  intro P Q v w z t hv hw hz ht
  obtain ⟨c,x,hc,pc,rfl⟩ := disk_frame A hv hz
  obtain ⟨d,y,hd,pd,rfl⟩ := disk_frame A hw ht
  let u := adjacent c d
  let m := Fin.append x y
  let D := matrixEval (u,m)
  refine ⟨c,d,x,y,diskClass JointGeometry.UniversalBundle.onSphere (shrinkReal D),
    hc,hd,⟨shrinkReal D,?_,rfl,?_,?_⟩,?_⟩
  · intro hs
    have hl := round_len D
    change squaredLength (shrinkReal D).val.val.2 = 1 at hs
    rw [hs,sub_self] at hl
    exact (inv_pos.mpr (show 0 < 1 + squaredLength D.val.2 by
      linarith [squaredLength_nonneg D.val.2])).ne hl
  · change both P.space Q.space = plane (matrixBase u)
    rw [matrix_plane]
    exact SetLike.coe_injective (sum_range pc pd (h := truncOp u) (adjacent_eval c d))
  · change (Real.sqrt (1+squaredLength (truncOp (adjacent c d) (Fin.append x y))))⁻¹ •
      truncOp (adjacent c d) (Fin.append x y) = _
    rw [adjacent_eval]
  · exact congrArg (fun a => moveBased (e _).symm (towerMap A (r+s) (q+p) a))
      (disk_eval A u m)

lemma adjacent_complex (hq : Even q) (hp : Even p)
    (c : Frame ℂ k (q/2)) (d : Frame ℂ l (p/2)) (x : Std ℂ k) (y : Std ℂ l) :
    realify (q+p) ((adjacent c d).eval (Fin.append x y)) =
      Fin.append (realify q (c.eval x)) (realify p (d.eval y)) := by
  rw [Nat.even_iff] at hq hp
  have eq (i : Fin (q/2+p/2)) : (adjacent c d).eval (Fin.append x y) i.val =
      Fin.append (truncOp c x) (truncOp d y) i := congrFun (adjacent_eval c d x y) i
  funext i
  cases i using Fin.addCases with
  | left i =>
    let j : Fin (q/2) := ⟨i.val/2,by omega⟩
    have e := eq (Fin.castAdd (p/2) j)
    rw [Fin.append_left] at e
    simp only [Fin.append_left,realify,Fin.val_castAdd]
    rw [show (adjacent c d).eval (Fin.append x y) (i.val/2) = c.eval x (i.val/2) from e]
  | right i =>
    let j : Fin (p/2) := ⟨i.val/2,by omega⟩
    have e := eq (Fin.natAdd (q/2) j)
    rw [Fin.append_right] at e
    simp only [Fin.append_right,realify,Fin.val_natAdd,Nat.even_iff]
    rw [show (q+i.val)/2 = (Fin.natAdd (q/2) j).val by simp [j]; omega,e,
      show (q+i.val)%2 = i.val%2 by omega]
    rfl

lemma real_image (m : ℕ) (c : Frame ℂ k N) :
    realify m '' (LinearMap.range c.eval : Set (ℕ → ℂ)) = range (fun v => realify m (c.eval v)) :=
  (Set.range_comp (realify m) c.eval).symm

theorem u_ring (A : Utower) (R : ThomRingSpec.Ring A) (h : A.blocks)
    (e : ∀ k, E.obj.stage (2*k) = A.level k)
    (a : Admissible .U r q) (b : Admissible .U s p) :
    RingFormula (uMaps A e) a b R (k := r/2) (l := s/2) (N := q/2) (M := p/2)
      (BasedMap.id _) (BasedMap.id _) (uLevel A e (by
        have := Nat.even_iff.mp (a.2.2 rfl).1
        have := Nat.even_iff.mp (b.2.2 rfl).1
        omega)) := by
  apply ringFormula _ _ _ _ h
  intro P Q v w z t _ _ hz ht
  obtain ⟨u,rfl,hP,rfl⟩ := hz
  obtain ⟨w,rfl,hQ,rfl⟩ := ht
  obtain ⟨⟨c,x⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) Charts.span_surjective u
  obtain ⟨⟨d,y⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (s/2) (p/2)) Charts.span_surjective w
  change (P.space : Set (V q)) = realify q '' (LinearMap.range c.eval : Set (ℕ → ℂ)) at hP
  change (Q.space : Set (V p)) = realify p '' (LinearMap.range d.eval : Set (ℕ → ℂ)) at hQ
  rw [real_image] at hP hQ
  obtain ⟨hr,hq⟩ := a.2.2 rfl
  obtain ⟨hs,hp⟩ := b.2.2 rfl
  have er : r+s = 2*(r/2+s/2) := by rw [Nat.even_iff] at hr hs; omega
  have eq : (q+p)/2 = q/2+p/2 := by rw [Nat.even_iff] at hq; omega
  have hSum := sum_range hP hQ (h := fun v => realify (q+p) ((adjacent c d).eval v))
    (adjacent_complex hq hp c d)
  obtain ⟨z,hz,he⟩ := u_read A e (PTOperations.add_ok a b) er eq
    (PTOperations.joined P Q).plane _ (adjacent c d) (Fin.append x y)
    (by rw [real_image]; exact hSum) (adjacent_complex hq hp c d x y).symm
  exact ⟨c,d,x,y,z,rfl,rfl,hz,he⟩
end Colimit

namespace Colimit
open PTStable ThomLevels JointGeometry.Spectra.Specs SpaceBridge
open IndexGeometry.TOP05.Sequential P202.Cellular
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open private smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option maxHeartbeats 1000000

section Shuffle
variable {B U : BasedSpace.{0}}

def combine (K L : Labels) :
    C(Spaces.plus K.K × Spaces.plus L.K,Spaces.plus (pairLabels K L).K) := by
  let e : (K.K ⊕ PUnit) × (L.K ⊕ PUnit) ≃ₜ
      (K.K × (L.K ⊕ PUnit)) ⊕ (PUnit × (L.K ⊕ PUnit)) := Homeomorph.sumProdDistrib
  let f : K.K × (L.K ⊕ PUnit) ≃ₜ (K.K × L.K) ⊕ (K.K × PUnit) := Homeomorph.prodSumDistrib
  let h : K.K × (L.K ⊕ PUnit) → (K.K × L.K) ⊕ PUnit :=
    Sum.elim Sum.inl (fun _ => .inr ⟨⟩) ∘ f
  have ch : Continuous h := (continuous_inl.sumElim continuous_const).comp f.continuous
  exact ⟨Sum.elim h (fun _ => .inr ⟨⟩) ∘ e,(ch.sumElim continuous_const).comp e.continuous⟩

structure Shuffle (B U : BasedSpace.{0}) (K L : Labels) where
  map : C(smash B (Spaces.plus K.K) × smash U (Spaces.plus L.K),
    smash (smash B U) (Spaces.plus (pairLabels K L).K))
  point : ∀ x y, (x = (smash B (Spaces.plus K.K)).point ∨
      y = (smash U (Spaces.plus L.K)).point) →
      map (x,y) = (smash (smash B U) (Spaces.plus (pairLabels K L).K)).point
  val : ∀ b u x y, map (smashPoint _ _ b (Sum.inl x),smashPoint _ _ u (Sum.inl y)) =
    smashPoint _ _ (smashPoint B U b u) (Sum.inl (x,y))

/-- Interchange the middle two smash factors, combining the compact labels. -/
def shuffle (B U : BasedSpace.{0}) [CompactSpace B] [CompactSpace U] [T2Space B] [T2Space U]
    (K L : Labels) : Shuffle B U K L := by
  let X := Spaces.plus K.K
  let Y := Spaces.plus L.K
  let Z := Spaces.plus (pairLabels K L).K
  let : CompactSpace X := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
  let : T2Space X := inferInstanceAs (T2Space (K.K ⊕ PUnit))
  let : CompactSpace Y := inferInstanceAs (CompactSpace (L.K ⊕ PUnit))
  let : T2Space Y := inferInstanceAs (T2Space (L.K ⊕ PUnit))
  let : CompactSpace Z := inferInstanceAs (CompactSpace ((K.K × L.K) ⊕ PUnit))
  let : T2Space Z := inferInstanceAs (T2Space ((K.K × L.K) ⊕ PUnit))
  let : T2Space (smash B X) := (smashFacts B X).2
  let : T2Space (smash U Y) := (smashFacts U Y).2
  let : T2Space (smash B U) := (smashFacts B U).2
  let : CompactSpace (smash B U) :=
    (show Function.Surjective (fun p : B × U => smashPoint B U p.1 p.2) from
      fun _ => Quot.exists_rep _).compactSpace (smashFacts B U).1
  let D := (B × X) × (U × Y)
  let q : C(D,smash B X × smash U Y) :=
    ⟨_,(smashFacts B X).1.prodMap (smashFacts U Y).1⟩
  have hq : IsQuotientMap q := by
    apply q.continuous.isClosedMap.isQuotientMap q.continuous
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := Quot.exists_rep x
    obtain ⟨b,rfl⟩ := Quot.exists_rep y
    exact ⟨(a,b),rfl⟩
  let m : C(D,smash (smash B U) Z) :=
    ⟨fun z => smashPoint _ _ (smashPoint B U z.1.1 z.2.1) (combine K L (z.1.2,z.2.2)),
      (smashFacts _ Z).1.comp (((smashFacts B U).1.comp
        (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
          ((combine K L).continuous.comp (continuous_fst.snd.prodMk continuous_snd.snd)))⟩
  have base (z : D) (h : (z.1.1 = B.point ∨ z.1.2 = X.point) ∨
      z.2.1 = U.point ∨ z.2.2 = Y.point) : m z = (smash (smash B U) Z).point := by
    rcases z with ⟨⟨b,x⟩,u,y⟩
    change smashPoint _ _ (smashPoint B U b u) (combine K L (x,y)) = _
    rcases h with (hb|hx)|hu|hy
    · exact smashBase (.inl (smashBase (.inl hb)))
    · apply smashBase
      right
      change x = X.point at hx
      subst x
      rfl
    · exact smashBase (.inl (smashBase (.inr hu)))
    · apply smashBase
      right
      change y = Y.point at hy
      subst y
      cases x <;> rfl
  have hm : Function.FactorsThrough m q := by
    intro z w e
    rcases (ThomLabels.pairEq z.1.1 w.1.1 z.1.2 w.1.2).mp (congrArg Prod.fst e) with h|h
    · rcases (ThomLabels.pairEq z.2.1 w.2.1 z.2.2 w.2.2).mp (congrArg Prod.snd e) with k|k
      · exact congrArg m (Prod.ext h k)
      · exact (base z (.inr k.1)).trans (base w (.inr k.2)).symm
    · exact (base z (.inl h.1)).trans (base w (.inl h.2)).symm
  have eq (z : D) : hq.lift m hm (q z) = m z := DFunLike.congr_fun (hq.lift_comp m hm) z
  refine ⟨hq.lift m hm,?_,fun b u x y => eq ((b,.inl x),u,.inl y)⟩
  rintro x y (rfl|rfl)
  · obtain ⟨b,rfl⟩ := Quot.exists_rep y
    exact (eq ((B.point,X.point),b)).trans (base _ (.inl (.inl rfl)))
  · obtain ⟨a,rfl⟩ := Quot.exists_rep x
    exact (eq (a,U.point,Y.point)).trans (base _ (.inr (.inl rfl)))

end Shuffle
end Colimit

namespace Colimit
open PTStable ThomLevels JointGeometry.Spectra.Specs SpaceBridge
open IndexGeometry.TOP05.Sequential P202.Cellular StructuredZeroCore PTOperations
open scoped Topology.Homotopy
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
attribute [local instance] productCW
set_option maxHeartbeats 1000000

variable {G : StructureGroup} {n m : ℕ} {X Y : TopCat.{0}}
  {E : SequentialSpectrum.{0}} (s : Stage G n X) (t : Stage G m Y)

abbrev factors := smash (stage G s.r s.q) (stage G t.r t.q)

def interchange : Shuffle (stage G s.r s.q) (stage G t.r t.q) s.labels t.labels :=
  let := stage_compact G s.r s.q
  let := stage_compact G t.r t.q
  let := stage_haus G s.r s.q
  let := stage_haus G t.r t.q
  shuffle _ _ _ _

/-- Smash the two cubical representatives in their given order, before
applying any multiplication on Thom spaces. -/
def pairedLoop : CubicalLoop (s.d+t.d)
    (smash (factors s t) (Spaces.plus (pairLabels s.labels t.labels).K)) := by
  let f := cube s.rep.f s.rep.based
  let g := cube t.rep.f t.rep.based
  let T := interchange s t
  have c : Continuous (fun v : Box (s.d+t.d) => v ∘ Fin.castAdd t.d) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd t.d j)
  have d : Continuous (fun v : Box (s.d+t.d) => v ∘ Fin.natAdd s.d) :=
    continuous_pi fun j => continuous_apply (Fin.natAdd s.d j)
  refine ⟨⟨fun v => T.map (f (v ∘ Fin.castAdd t.d),g (v ∘ Fin.natAdd s.d)),
    T.map.continuous.comp ((f.val.continuous.comp c).prodMk (g.val.continuous.comp d))⟩,?_⟩
  rintro v ⟨i,hi⟩
  apply T.point
  cases i using Fin.addCases with
  | left j => exact .inl (GenLoop.boundary f _ ⟨j,hi⟩)
  | right j => exact .inr (GenLoop.boundary g _ ⟨j,hi⟩)

lemma paired_inside (x : V s.d) (y : V t.d) :
    pairedLoop s t (inside (Fin.append x y)) =
      (interchange s t).map (s.rep.f ↑x,t.rep.f ↑y) := by
  apply congrArg (interchange s t).map
  apply Prod.ext
  · change cube s.rep.f s.rep.based (inside (Fin.append x y) ∘ Fin.castAdd t.d) = _
    rw [show inside (Fin.append x y) ∘ Fin.castAdd t.d = inside x by
      funext i; simp [inside],cube_inside]
  · change cube t.rep.f t.rep.based (inside (Fin.append x y) ∘ Fin.natAdd s.d) = _
    rw [show inside (Fin.append x y) ∘ Fin.natAdd s.d = inside y by
      funext i; simp [inside],cube_inside]

open JointTopology.Homotopy in
def pairedLabels : C((pairLabels s.labels t.labels).K,kProduct X Y) :=
  ⟨_,HCGMaps.liftContinuous (X := X × Y) (s.i.prodMap t.i).continuous⟩

section Homotopy
variable {B U C Z : BasedSpace.{0}} [CompactSpace B] [T2Space B] [CompactSpace U] [T2Space U]
lemma smash_hom {f g : BasedMap B C} (h : f.hom.HomotopicRel g.hom {B.point})
    (i : BasedMap U Z) {d : ℕ} (a : CubicalLoop d (smash B U)) :
    GenLoop.Homotopic (mapLoop (ThomLabels.smashMap f i) a)
      (mapLoop (ThomLabels.smashMap g i) a) := by
  obtain ⟨H⟩ := h
  let F (t : I) : BasedMap B C := ⟨⟨fun x => H (t,x),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    (H.eq_fst t (mem_singleton _)).trans f.point_eq⟩
  have h₀ : F 0 = f := BasedMap.ext fun x => H.apply_zero x
  have h₁ : F 1 = g := BasedMap.ext fun x => H.apply_one x
  refine ⟨{ toFun := fun z => ThomLabels.smashMap (F z.1) i (a z.2)
            continuous_toFun := (smash_continuous F i H.continuous).comp
              (continuous_fst.prodMk (a.val.continuous.comp continuous_snd))
            map_zero_left := fun v => by rw [h₀]; rfl
            map_one_left := fun v => by rw [h₁]; rfl
            prop' := ?_ }⟩
  intro t v hv
  change ThomLabels.smashMap (F t) i (a v) = _
  rw [GenLoop.boundary a v hv,BasedMap.point_eq]
  exact (GenLoop.boundary (mapLoop (ThomLabels.smashMap f i) a) v hv).symm
end Homotopy

variable [CWStructure X] [CWStructure Y]

/-- Evaluation of a finite level multiplication on the smash of the input
spheres and the ordered pair of labels. -/
def mulValue (f : BasedMap (factors s t) (E.obj.stage (s.r+t.r))) :
    stablePi (spectrum E (kProduct X Y)) (n+m : ℕ) :=
  PTStable.value (A := spectrum E (kProduct X Y)) (r := s.r+t.r) (d := s.d+t.d)
    (by rw [s.size,t.size]; omega)
    (mapLoop (ThomLabels.smashMap f (TheoriesSpec.plusMap (pairedLabels s t))) (pairedLoop s t))

lemma mulValue_hom {f g : BasedMap (factors s t) (E.obj.stage (s.r+t.r))}
    (h : f.hom.HomotopicRel g.hom {(factors s t).point}) :
    mulValue s t f = mulValue s t g := by
  let := stage_compact G s.r s.q
  let := stage_compact G t.r t.q
  let := stage_haus G s.r s.q
  let := stage_haus G t.r t.q
  let : T2Space (factors s t) := (smashFacts _ _).2
  let : CompactSpace (factors s t) :=
    (show Function.Surjective (fun p : stage G s.r s.q × stage G t.r t.q =>
      smashPoint _ _ p.1 p.2) from fun _ => Quot.exists_rep _).compactSpace (smashFacts _ _).1
  let K := pairLabels s.labels t.labels
  let : CompactSpace (Spaces.plus K.K) := inferInstanceAs (CompactSpace (K.K ⊕ PUnit))
  let : T2Space (Spaces.plus K.K) := inferInstanceAs (T2Space (K.K ⊕ PUnit))
  unfold mulValue
  apply value_hom
  exact smash_hom h (TheoriesSpec.plusMap (pairedLabels s t)) (pairedLoop s t)

theorem mulValue_block {J : Inclusions G E}
    {g : BasedMap (factors s t) (E.obj.stage (s.r+t.r))} (hg : OnBlocks J s.ok t.ok g)
    (p : ProductMap s t) (hp : Block s t p) :
    mulValue s t g = stageValue J (liftStage (productStage s t p)) := by
  let w := liftStage (productStage s t p)
  let f := ThomLabels.smashMap g (TheoriesSpec.plusMap (pairedLabels s t))
  suffices eq : mapLoop f (pairedLoop s t) = stageLoop J w from
    congrArg (PTStable.value (A := spectrum E (kProduct X Y)) w.size) eq
  apply GenLoop.ext
  intro v
  rcases cube_cases v with e|⟨x,rfl⟩
  · exact (GenLoop.boundary _ _ e).trans (GenLoop.boundary _ _ e).symm
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := ℝ) (r := s.d) (s := t.d)).surjective x
  let i := pairedLabels s t
  let j := ThomLabels.smashMap (J _ _ (add_ok s.ok t.ok)) (TheoriesSpec.plusMap i)
  change f (pairedLoop s t (inside (Fin.append x y))) =
    j (cube p.f p.based (inside (Fin.append x y)))
  rw [paired_inside,cube_inside]
  by_cases h : s.rep.f ↑x = (Target G s.r s.q s.labels.K).point ∨
      t.rep.f ↑y = (Target G t.r t.q t.labels.K).point
  · rw [(interchange s t).point _ _ h,(hp x y).1 h,f.point_eq,j.point_eq]
  obtain ⟨P,v,a,hv⟩ := reads_exists s.ok _ (fun e => h (.inl e))
  obtain ⟨Q,u,b,hu⟩ := reads_exists t.ok _ (fun e => h (.inr e))
  have hz := (hp x y).2 _ _ (selfDatum P) (selfDatum Q) _
    (Result41.Blocks.ordered_sum _ _) _ _ _ _ hv hu
  obtain ⟨hv,z,hz',h1⟩ := hv
  obtain ⟨hu,k,hk,h2⟩ := hu
  obtain ⟨l,hl,el⟩ := hg P Q v u z k hv hu hz' hk
  obtain ⟨_,c,hc,h3⟩ := hz
  have ec : c = l := same_chart hc hl
  rw [h1,h2,(interchange s t).val,h3,ec]
  exact congrArg (fun w => smashPoint (E.obj.stage (s.r+t.r)) (Spaces.plus (kProduct X Y))
    w (Sum.inl (i (a,b)))) el.symm

variable {F : Type} [RCLike F] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame F r N × JointTopology.Bundles.Frames.Std F r → T r N}
  {W : Tower F T ev} {k l N M : ℕ}

/-- Use the original ring multiplication in the actual colimit. The three
instances of the hypothesis are `o_ring`, `so_ring` and `u_ring`. -/
theorem ThomModel.external_ring (A : ThomModel G) (hs : 4 ∣ s.r) (ht : 4 ∣ t.r)
    {R : ThomRingSpec.Ring W} {i : BasedMap (stage G s.r s.q) (compactify (T k N))}
    {j : BasedMap (stage G t.r t.q) (compactify (T l M))}
    {out : BasedMap (W.level (k+l)) (A.E.obj.stage (s.r+t.r))}
    (h : RingFormula A.J s.ok t.ok R i j out) :
    ∃ f : BasedMap (factors s t) (A.E.obj.stage (s.r+t.r)),
      (∀ z u, f (smashPoint _ _ z u) =
        out (R.mul k l (towerMap W k N (i z)) (towerMap W l M (j u)))) ∧
      A.external (stageValue A.J s) (stageValue A.J t) = mulValue s t f := by
  obtain ⟨f,g,H,hf,hg⟩ := h
  obtain ⟨p,hp⟩ := block_exists s t
  refine ⟨f,hf,?_⟩
  apply (A.external_unique _ _).unique (A.external_unique _ _).choose_spec.1
  exact ⟨s,t,p,hs,ht,hp,rfl,rfl,((mulValue_hom s t H).trans (mulValue_block s t hg p hp)).symm⟩

open ThomRingSpec

/-- A restriction of the Thom ring multiplication to the finite-stage
inclusions used to evaluate the two input classes. -/
def RingRestriction {E : SequentialSpectrum.{0}} {r s q p : ℕ} :
    ∀ {G : StructureGroup}, Inclusions G E →
      BasedMap (smash (stage G r q) (stage G s p)) (E.obj.stage (r+s)) → Prop
  | .framed,_,_ => False
  | .O,J,f => ∃ (W : Otower) (e : ∀ k, E.obj.stage k = W.level k) (R : ThomRingSpec.Ring W),
      J = oMaps W e ∧ ∀ z u, f (smashPoint _ _ z u) =
        moveBased (e _).symm (R.mul r s (towerMap W r q (diskMap W r q z))
          (towerMap W s p (diskMap W s p u)))
  | .SO,J,f => ∃ (W : SOtower) (e : ∀ k, E.obj.stage k = W.level k) (R : ThomRingSpec.Ring W),
      J = soMaps W e ∧ ∀ z u, f (smashPoint _ _ z u) =
        moveBased (e _).symm (R.mul r s (towerMap W r q z) (towerMap W s p u))
  | .U,J,f => ∃ (W : Utower) (e : ∀ k, E.obj.stage (2*k) = W.level k)
      (R : ThomRingSpec.Ring W) (hr : r+s = 2*(r/2+s/2)),
      J = uMaps W e ∧ ∀ z u, f (smashPoint _ _ z u) =
        uLevel W e hr (R.mul (r/2) (s/2)
          (towerMap W (r/2) (q/2) z) (towerMap W (s/2) (p/2) u))

/-- On the cofinal ranks, smash the sphere representatives, keep the two
labels and apply the Thom ring multiplication. This computes the external
product appearing in `ThomModel.product` for all three structure groups. -/
theorem ThomModel.ring_product (A : ThomModel G) (hs : 4 ∣ s.r) (ht : 4 ∣ t.r) :
    ∃ f : BasedMap (factors s t) (A.E.obj.stage (s.r+t.r)), RingRestriction A.J f ∧
      A.external (stageValue A.J s) (stageValue A.J t) = mulValue s t f := by
  obtain ⟨E,J,m,h⟩ := A
  cases h with
  | ordinary W d red shifts =>
    let A : ThomModel .O := ⟨_,_,m,.ordinary W d red shifts⟩
    let e : ∀ k, A.E.obj.stage k = W.level k := fun _ => rfl
    obtain ⟨R,blocks,_⟩ := shifts
    obtain ⟨f,hf,hv⟩ := A.external_ring s t hs ht (o_ring W R blocks e s.ok t.ok)
    exact ⟨f,⟨W,e,R,rfl,hf⟩,hv⟩
  | oriented W d red shifts =>
    let A : ThomModel .SO := ⟨_,_,m,.oriented W d red shifts⟩
    let e : ∀ k, A.E.obj.stage k = W.level k := fun _ => rfl
    obtain ⟨R,blocks,_⟩ := shifts
    obtain ⟨f,hf,hv⟩ := A.external_ring s t hs ht (so_ring W R blocks e s.ok t.ok)
    exact ⟨f,⟨W,e,R,rfl,hf⟩,hv⟩
  | complex W d red shifts E inter =>
    let A : ThomModel .U := ⟨_,_,m,.complex W d red shifts E inter⟩
    let e : ∀ k, A.E.obj.stage (2*k) = W.level k := fun k => (inter k).1
    obtain ⟨R,blocks,_⟩ := shifts
    obtain ⟨f,hf,hv⟩ := A.external_ring s t hs ht (u_ring W R blocks e s.ok t.ok)
    exact ⟨f,⟨W,e,R,by omega,rfl,hf⟩,hv⟩

end Colimit

theorem result : Result44Spec.result := ⟨correspondence,Colimit.comparison⟩

end IndexGeometry.TOP05.Result44
