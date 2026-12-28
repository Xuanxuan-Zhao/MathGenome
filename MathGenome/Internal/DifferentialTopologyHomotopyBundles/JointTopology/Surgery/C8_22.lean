import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_22
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_21
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFlowProduct
import Mathlib.Topology.Compactness.LocallyFinite

namespace JointTopology.SecondIsotopy
open Whitney Control AmbientTubes ControlOver SmoothManifolds FiniteRegularityData
  TargetFlow OverFlow Set
noncomputable section
universe u v r t
open Filter Topology FrameData
open private Control.fieldChange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBaseLiftStep
open private TargetFlow.class_inj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
set_option maxHeartbeats 1200000

variable {n m q : ℕ} {k l b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r}
  {P : Type t} [TopologicalSpace P] {Q : Manifold q b P}
  (D : Stratification S X ι) (E : Stratification R Y κ)

theorem targetFamily {f : N → P} (hQ : IsBoundaryless Q) (hf : IsSmooth R Q f)
    (sub : ∀ j, MapClassData.IsSubmersion (E.piece j).smooth Q (fun x => f x.val)) :
    SubmersiveFamily E Q (fun y => f y.val) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  exact ⟨hQ,cf.comp continuous_subtype_val,fun j => ⟨fun x =>
    manifoldContDiffAt_comp R.smoothStructure.property.1.1
      ((E.piece j).embedded.1 x) (hf x.val),sub j⟩⟩

theorem sourceFamily {g : X → Y} (G : Along D E g) (cg : Continuous g)
    (sub : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth
      (E.piece (G.star i)).smooth (G.restr i))
    {f : Y → P} (hf : SubmersiveFamily E Q f) :
    SubmersiveFamily D Q (f ∘ g) := by
  refine ⟨hf.1,hf.2.1.comp cg,fun i => ?_⟩
  have eq : (f ∘ g) ∘ pieceIncl D i = (f ∘ pieceIncl E (G.star i)) ∘ G.restr i :=
    funext fun x => congrArg f (Subtype.ext (G.agrees i x).symm)
  rw [eq]
  obtain ⟨sm,su⟩ := hf.2.2 (G.star i)
  have sc : IsSmooth (D.piece i).smooth Q ((f ∘ pieceIncl E (G.star i)) ∘ G.restr i) :=
    fun x => manifoldContDiffAt_comp (E.piece (G.star i)).smooth.smoothStructure.property.1.1
      (G.smooth i x) (sm (G.restr i x))
  refine ⟨sc, fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := (E.piece (G.star i)).smooth.smoothStructure.property.1.1 (G.restr i x)
  obtain ⟨e,he,hz⟩ := Q.smoothStructure.property.1.1 ((f ∘ pieceIncl E (G.star i)) (G.restr i x))
  have inv := MapClasses.chart_invariants (D.piece i).smooth Q _
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) sc) x c e hc he hx hz
  apply inv.2.2.mpr
  rw [FiniteRegularity.chartDerivative_comp ⊤ le_top c d e (G.restr i)
    (f ∘ pieceIncl E (G.star i)) x hx (G.smooth i x).1
    ((G.smooth i x).2 c hc d hd hx hy) ((sm _).2 d hd e he hy hz)]
  have a := MapClasses.chart_invariants (D.piece i).smooth (E.piece (G.star i)).smooth _
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) (G.smooth i)) x c d hc hd hx hy
  have b' := MapClasses.chart_invariants (E.piece (G.star i)).smooth Q _
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) sm) _ d e hd he hy hz
  exact (b'.2.2.mp (su _)).comp (a.2.2.mp (sub i x))

private theorem constantInChart (c : ModelChart q b P) (hc : c ∈ Q.smoothStructure.val)
    (all : ∀ p, p ∈ c.source) (v : Euclidean q) :
    Control.SmoothField Q (fun p => tangentClass _ p c hc (all p) v) := by
  intro d hd x hx
  exact Control.fieldChange (R := Q) hc (all x) (VectorSmoothAt.const _ v x)
    (Eventually.of_forall fun y => ⟨all y,rfl⟩) d hd hx

theorem compatibleTarget {T : FullSystem.{u,r,u,0} E} {f : N → P}
    (pres : Preserves E T f) (pc : ProjectionCommutes E T) (rc : RadiusCommutes E T)
    (inc : Incidence E T) (rank : Rank E T) :
    Compatible E (toControl E T) (fun y => f y.val) := by
  refine ⟨?_,fun i _ x h => (pres i (mem_univ i) x.val h).symm,?_⟩
  · intro i _ j ne x h
    have ij := inc i (mem_univ i) j ne x h
    exact ⟨ij, rank i (mem_univ i) j ij x h⟩
  · intro i _ j _ ij x ha hb h
    exact ⟨pc i (mem_univ i) j (mem_univ j) ij x.val ha hb h,
      rc i (mem_univ i) j (mem_univ j) ij x.val ha hb h⟩

/-- After localization, the chart covers the whole parameter manifold.
The coordinate map h has the open convex image V as codomain. -/
theorem simultaneous [Finite ι] [Finite κ]
    (g : M → N) (hg : MapsTo g X Y) (G : Along D E (MapsTo.restrict g X Y hg))
    (cx : IsClosed X) (cy : IsClosed Y) (wd : IsWhitney D) (we : IsWhitney E)
    (sg : IsSmooth S R g)
    (subg : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth
      (E.piece (G.star i)).smooth (G.restr i))
    (thom : ∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, x.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
          (G.restr i) (G.restr j) x)
    (hQ : IsBoundaryless Q) (f : N → P) (sf : IsSmooth R Q f)
    (subf : ∀ j, MapClassData.IsSubmersion (E.piece j).smooth Q (fun x => f x.val))
    (pg : ∀ K : Set Y, IsCompact K → IsCompact (MapsTo.restrict g X Y hg ⁻¹' K))
    (c : ModelChart q b P) (hc : c ∈ Q.smoothStructure.val) (all : ∀ p, p ∈ c.source)
    (V : Set (Euclidean q)) (op : IsOpen V) (cv : Convex ℝ V)
    (h : Y → V) (eq : ∀ y, (h y).val = (c (f y.val)).val)
    (ch : Continuous h) (ph : ∀ K : Set V, IsCompact K → IsCompact (h ⁻¹' K))
    (v : Euclidean q) :
    ∃ (ξ : Fields E) (η : Fields D) (Φ : ℝ × Y → Y) (Ψ : ℝ × X → X),
      Assembled E ξ V h v Φ ∧ Assembled D η V (h ∘ MapsTo.restrict g X Y hg) v Ψ ∧
      ∀ x s, (h (MapsTo.restrict g X Y hg x)).val + s • v ∈ V →
        MapsTo.restrict g X Y hg (Ψ (s,x)) = Φ (s,MapsTo.restrict g X Y hg x) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (sg x).1
  obtain ⟨T,pres,pc,rc,inc,rank⟩ := targetTubes E cy we Q hQ f sf subf
  have co := compatibleTarget E pres pc rc inc rank
  have co' : Compatible E (toControl E T) h := by
    refine ⟨co.1,?_,co.2.2⟩
    intro i hi x hx
    apply Subtype.ext
    rw [eq,eq]
    exact congrArg (fun p => (c p).val) (co.2.1 i hi x hx)
  obtain ⟨U,_,_,over⟩ := SourceTubes.sourceTubes D E g hg G cx cy wd we sg subg thom T pc
  obtain ⟨ξ,ctrl,push⟩ := controlledLift E (toControl E T) Q (fun y => f y.val)
    ⟨cy,inferInstance,targetFamily E hQ sf subf,co⟩ _ (constantInChart (Q := Q) c hc all v)
  obtain ⟨η,rel⟩ := OverStep.overLift D E g hg G U T cg wd over subg thom ξ ctrl
  refine ⟨ξ,η,overAssembly D E U T _ G η ξ V h v cx op cv ch ph
    ((cg.comp continuous_subtype_val).subtype_mk _) pg co' rel ?_⟩
  intro j x
  obtain ⟨e,he,hx⟩ := (E.piece j).smooth.smoothStructure.property.1.1 x
  obtain ⟨a,ha,der⟩ := push j x e he c hc hx (all _)
  let F := fun y : (E.piece j).carrier => f y.val
  have sm : IsSmooth (E.piece j).smooth Q F := ((targetFamily E hQ sf subf).2.2 j).1
  refine ⟨e,he,hx,a,chartDerivative e c F x,ha,?_,TargetFlow.class_inj Q _ c hc (all _) der⟩
  have de := FiniteRegularity.chartDerivative_exists ⊤ le_top e c F x
    ((sm x).2 e he c hc hx (all _))
  exact (show (fun y => (c (F y)).val) = (fun y => (h (inclusion E j y)).val) from
    funext fun y => (eq (inclusion E j y)).symm) ▸ de

open BoxFlow MaximalFlowData

/-- Transfer smooth dependence from the presentation of a stratum to
the original ambient charts, on any continuously parametrized domain. -/
theorem assembledPiece {ξ : Fields D} {V : Set (Euclidean q)} {h : X → V}
    {v : Euclidean q} {Φ : ℝ × X → X} (asmb : Assembled D ξ V h v Φ)
    (i : ι) {Z : Type*} [TopologicalSpace Z] (x : Z → (D.piece i).carrier)
    (s : Z → ℝ) (cx : Continuous x) (cs : Continuous s)
    (dom : ∀ z, (h (inclusion D i (x z))).val + s z • v ∈ V) :
    let y := fun z => (Φ (s z,inclusion D i (x z))).val
    (∀ z, y z ∈ (D.piece i).carrier) ∧
    ∀ z, ∀ c ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
      (x z).val ∈ c.source → y z ∈ d.source →
      JointExtension (fun a => ((c (x a).val).val,s a)) (fun a => (d (y a)).val) z := by
  obtain ⟨A,_,_,F,_,_,smooth,ag⟩ := asmb.2.1 i
  let w := fun z => (s z,x z)
  have cw : Continuous w := cs.prodMk cx
  have hw : ∀ z, w z ∈ flowDomain F := fun z => (ag (x z) (s z)).1.mpr (dom z)
  have eq : (fun z => (Φ (s z,inclusion D i (x z))).val) =
      fun z => (flow F (w z)).val :=
    funext fun z => congrArg Subtype.val ((ag (x z) (s z)).2 (hw z))
  rw [eq]
  refine ⟨fun z => (flow F (w z)).property,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨e,he,xe⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (x z)
  obtain ⟨a,ha,xa⟩ := A.atlas.smoothStructure.property.1.1 (x z)
  obtain ⟨b',hb,yb⟩ := A.atlas.smoothStructure.property.1.1 (flow F (w z))
  have tr : Germ (fun t => (e t).val) (fun t => (a t).val) (x z) :=
    (A.toAtlas _).2 e he a ha xe xa
  have inp := (tr.pull cx).comp ((recover _ _ c hc hx e he xe).pull cx)
  have sm := smooth _ (hw z)
  have mid : Germ (fun t : ℝ × (D.piece i).carrier => (t.1,(a t.2).val))
      (fun t => (b' (flow F t)).val) (w z) := sm.2 a ha b' hb xa yb
  have out : Germ (fun t => (b' t).val) (fun t => (d t.val).val) (flow F (w z)) :=
    (manifoldContDiffAt_comp (D.piece i).smooth.smoothStructure.property.1.1
      (A.fromAtlas _) ((D.piece i).embedded.1 _)).2 b' hb d hd yb hy
  have last : Germ (fun t => (b' (flow F (w t))).val)
      (fun t => (d (flow F (w t)).val).val) z := by
    obtain ⟨U,o,m,G,dG,r⟩ := out
    exact ⟨U,o,m,G,dG,r.comp_tendsto (sm.1.tendsto.comp (cw.tendsto z))⟩
  have start := same (fun t => ((c (x t).val).val,s t)) z
  exact last.comp ((mid.pull cw).comp ((start.post Prod.snd contDiff_snd).pair
    (inp.comp (start.post Prod.fst contDiff_fst))))

variable {p : P} {U : Set P} (B : Box Q p U)

def rect := {z : Euclidean q | ∀ j, z j ∈ B.I j}

def direction (j : Fin q) : Euclidean q := fun i => if i = j then 1 else 0

theorem rect_open : IsOpen (rect B) := by
  unfold rect
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (B.intervals i).1.preimage (continuous_apply i)

theorem rect_convex : Convex ℝ (rect B) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_iff_ordConnected.mpr (B.intervals i).2) (hx i) (hy i) ha hb hab

def part (X V : Set M) : Set V := Subtype.val ⁻¹' X

variable {f : M → P}

abbrev onX (X : Set M) (f : M → P) (x : X) := f x.val

def cutEquiv (X : Set M) (f : M → P) (U : Set P) :
    OverSet (onX X f) U ≃ₜ part X (f ⁻¹' U) where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun y := ⟨⟨y.val.val,y.property⟩,y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _

def chartBase (X : Set M) (f : M → P) (x : part X (f ⁻¹' U)) : rect B :=
  ⟨(B.c (f x.val.val)).val, by
    rw [show rect B = _ from B.rect.symm]
    exact ⟨_,x.val.property,rfl⟩⟩

theorem time_mem (j : Fin q) (z : Times B (onX X f) j) :
    (chartBase B X f (cutEquiv X f U z.val.1)).val + z.val.2 • direction j ∈ rect B := by
  intro i
  change coord B (base z.val.1) i + z.val.2 * (if i = j then 1 else 0) ∈ B.I i
  by_cases e : i = j
  · subst i
    simpa using z.property
  · rw [ite_eq_right e,mul_zero,add_zero]
    exact (chartBase B X f (cutEquiv X f U z.val.1)).property i

/-- Restricted pieces and ambient charts needed to bring a flow back
to the given stratification. -/
structure CutCharts (D : Stratification S X ι) (W : Set M)
    {L : Manifold n k W} {δ : Type*} (A : Stratification L (part X W) δ) : Prop where
  chart : ∀ (x : W) (c : ModelChart n k M), c ∈ S.smoothStructure.val → x.val ∈ c.source →
    ∃ d ∈ L.smoothStructure.val, x ∈ d.source ∧ ∀ y : W, d y = c y.val
  piece : ∀ i, (∃ x : W, x.val ∈ (D.piece i).carrier) →
    ∃ a, ∀ x : W, x ∈ (A.piece a).carrier ↔ x.val ∈ (D.piece i).carrier

variable {L : Manifold n k (f ⁻¹' U)} {δ : Type*}
  (A : Stratification L (part X (f ⁻¹' U)) δ)
  (Φ : Fin q → ℝ × part X (f ⁻¹' U) → part X (f ⁻¹' U))

def stepOn (j : Fin q) (z : Times B (onX X f) j) : OverSet (onX X f) U :=
  (cutEquiv X f U).symm (Φ j (z.val.2,cutEquiv X f U z.val.1))

abbrev PieceTimes (j : Fin q) (i : ι) :=
  {z : Times B (onX X f) j // z.val.1.val.val ∈ (D.piece i).carrier}

variable (cut : CutCharts D (f ⁻¹' U) A)
  (run : ∀ j, ∃ ξ, Assembled A ξ (rect B) (chartBase B X f) (direction j) (Φ j))

include cut run in
theorem staysSmooth (j : Fin q) (i : ι) (z : PieceTimes D B (f := f) j i) :
    (stepOn B Φ j z.val).val.val ∈ (D.piece i).carrier ∧
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
      z.val.val.1.val.val ∈ c.source → (stepOn B Φ j z.val).val.val ∈ d.source →
      JointExtension (fun t : PieceTimes D B (f := f) j i =>
        ((c t.val.val.1.val.val).val,t.val.val.2))
        (fun t => (d (stepOn B Φ j t.val).val.val).val) z := by
  obtain ⟨a,ha⟩ := cut.piece i ⟨(cutEquiv X f U z.val.val.1).val,z.property⟩
  let x := fun t : PieceTimes D B (f := f) j i =>
    (⟨(cutEquiv X f U t.val.val.1).val,(ha _).mpr t.property⟩ : (A.piece a).carrier)
  have cx : Continuous x :=
    ((cutEquiv X f U).continuous.comp continuous_subtype_val.subtype_val.fst).subtype_val.subtype_mk _
  obtain ⟨ξ,hξ⟩ := run j
  have sm := assembledPiece A hξ a x (fun t => t.val.val.2) cx
    continuous_subtype_val.subtype_val.snd (fun t => time_mem B j t.val)
  refine ⟨(ha _).mp (sm.1 z),?_⟩
  intro c hc d hd hx hy
  obtain ⟨e,he,xe,ec⟩ := cut.chart (x z).val c hc hx
  obtain ⟨r,hr,yr,rd⟩ := cut.chart (Φ j (z.val.val.2,cutEquiv X f U z.val.val.1)).val d hd hy
  have g := sm.2 z e he r hr xe yr
  simp only [ec,rd] at g
  exact g

def originalFlows (fam : SubmersiveFamily D Q (onX X f))
    (cuts : CutCharts D (f ⁻¹' U) A)
    (runs : ∀ j, ∃ ξ, Assembled A ξ (rect B) (chartBase B X f) (direction j) (Φ j)) :
    Flows B D (onX X f) where
  family := fam
  act := stepOn B Φ
  cont j := by
    obtain ⟨_,h⟩ := runs j
    exact (cutEquiv X f U).symm.continuous.comp
      (h.1.comp_continuous (continuous_subtype_val.snd.prodMk
        ((cutEquiv X f U).continuous.comp continuous_subtype_val.fst)) (time_mem B j))
  translate j z i := by
    obtain ⟨_,h⟩ := runs j
    have e := congrFun (((h.2.2 (cutEquiv X f U z.val.1)).2 z.val.2 (time_mem B j z)).1) i
    change coord B (base (stepOn B Φ j z)) i =
      coord B (base z.val.1) i + z.val.2 * (if i = j then 1 else 0) at e
    rw [e]
    by_cases ij : i = j <;> simp [ij]
  undo j z w ew et := by
    obtain ⟨_,h⟩ := runs j
    have e := ((h.2.2 (cutEquiv X f U z.val.1)).2 z.val.2 (time_mem B j z)).2.2.1
    unfold stepOn
    rw [ew,et]
    exact congrArg (cutEquiv X f U).symm e
  stays j z i hi := (staysSmooth D B A Φ cuts runs j i ⟨z,hi⟩).1
  smooth j i z := (staysSmooth D B A Φ cuts runs j i z).2

section Square
variable {g : M → N} {F : N → P} (hg : MapsTo g X Y)
  {L' : Manifold n k ((F ∘ g) ⁻¹' U)} {L'' : Manifold m l (F ⁻¹' U)}
  {α β : Type*} (C : Stratification L' (part X ((F ∘ g) ⁻¹' U)) α)
  (H : Stratification L'' (part Y (F ⁻¹' U)) β)

def overMap (g : M → N) (F : N → P) (U : Set P) :
    ((F ∘ g) ⁻¹' U) → (F ⁻¹' U) := fun x => ⟨g x.val,x.property⟩

include hg in
theorem overMaps : MapsTo (overMap g F U) (part X ((F ∘ g) ⁻¹' U)) (part Y (F ⁻¹' U)) :=
  fun _ hx => hg hx

abbrev between (F : N → P) (U : Set P) :=
  MapsTo.restrict (overMap g F U) _ _ (overMaps (F := F) (U := U) hg)

theorem square
    (fam : SubmersiveFamily E Q (onX Y F))
    (fam' : SubmersiveFamily D Q (onX X (F ∘ g)))
    (src : CutCharts D ((F ∘ g) ⁻¹' U) C) (tgt : CutCharts E (F ⁻¹' U) H)
    (flows : ∀ j : Fin q,
      ∃ (ξ : Fields H) (η : Fields C) (φ : ℝ × part Y (F ⁻¹' U) → part Y (F ⁻¹' U))
        (ψ : ℝ × part X ((F ∘ g) ⁻¹' U) → part X ((F ∘ g) ⁻¹' U)),
        Assembled H ξ (rect B) (chartBase B Y F) (direction j) φ ∧
        Assembled C η (rect B) (chartBase B X (F ∘ g)) (direction j) ψ ∧
        ∀ x s, (chartBase B X (F ∘ g) x).val + s • direction j ∈ rect B →
          between hg F U (ψ (s,x)) = φ (s,between hg F U x)) :
    ∃ a e, ProductSquare D E Q (onX Y F) (MapsTo.restrict g X Y hg) p U a e := by
  choose ξ η φ ψ hφ hψ comm using flows
  let T := originalFlows E B H φ fam tgt (fun j => ⟨ξ j,hφ j⟩)
  let W := originalFlows D B C ψ fam' src (fun j => ⟨η j,hψ j⟩)
  obtain ⟨e,_,_,natural⟩ := BoxFlow.product.{u,r,t,u,v} T
  have co : Intertwines T (MapsTo.restrict g X Y hg) W := by
    intro j z
    exact congrArg (fun y => ((cutEquiv Y F U).symm y).val)
      (comm j (cutEquiv X (F ∘ g) U z.val.1) z.val.2 (time_mem (X := X) (f := F ∘ g) B j z))
  obtain ⟨a,h⟩ := natural (E := D) (MapsTo.restrict g X Y hg) W co
  exact ⟨a,e,h⟩
end Square

/-- Forgetting the ambient restriction embeds the new closed subset
in the original one. -/
def forget (X W : Set M) (x : part X W) : X := ⟨x.val.val,x.property⟩

theorem compactForget {W : Set M} {K : Set (part X W)} :
    IsCompact K ↔ IsCompact (forget X W '' K) := by
  rw [Subtype.isCompact_iff,Subtype.isCompact_iff,Subtype.isCompact_iff,
    image_image,image_image]
  rfl

theorem properOver {g : M → N} {F : N → P} (hg : MapsTo g X Y)
    (pg : ∀ K : Set Y, IsCompact K → IsCompact (MapsTo.restrict g X Y hg ⁻¹' K))
    (K : Set (part Y (F ⁻¹' U))) (hk : IsCompact K) :
    IsCompact (between hg F U ⁻¹' K) := by
  rw [compactForget]
  convert pg _ (compactForget.mp hk) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,eq⟩
    have e : y.val.val = g x.val := congrArg Subtype.val eq
    have hx : F (g x.val) ∈ U := e ▸ (show F y.val.val ∈ U from y.val.property)
    let z : part X ((F ∘ g) ⁻¹' U) := ⟨⟨x.val,hx⟩,x.property⟩
    have ez : between hg F U z = y := Subtype.ext (Subtype.ext e.symm)
    exact ⟨z,show between hg F U z ∈ K from ez.symm ▸ hy,rfl⟩

def boxInverse (z : rect B) : P :=
  B.c.symm ⟨z.val,by
    have hz := B.rect.symm.subset z.property
    obtain ⟨y,_,e⟩ := hz
    exact e ▸ (B.c y).property⟩

theorem inverse_props (z : rect B) :
    boxInverse B z ∈ U ∧ (B.c (boxInverse B z)).val = z.val ∧
    (⟨z.val,by
      have hz := B.rect.symm.subset z.property
      obtain ⟨y,_,e⟩ := hz
      exact e ▸ (B.c y).property⟩ : ModelData.ModelSpace q b) ∈ B.c.target := by
  have hz := B.rect.symm.subset z.property
  obtain ⟨y,hy,e⟩ := hz
  have he : boxInverse B z = y :=
    (congrArg B.c.symm (Subtype.ext e.symm)).trans (B.c.left_inv (B.sub hy))
  rw [he]
  refine ⟨hy,e,?_⟩
  convert B.c.map_source (B.sub hy) using 1
  exact Subtype.ext e.symm

theorem properChart (pf : ∀ K : Set P, IsCompact K → IsCompact (onX X f ⁻¹' K))
    (K : Set (rect B)) (hk : IsCompact K) : IsCompact (chartBase B X f ⁻¹' K) := by
  have ci : Continuous (boxInverse B) := by
    apply ContinuousOn.comp_continuous B.c.continuousOn_symm
    · exact continuous_subtype_val.subtype_mk _
    · exact fun z => (inverse_props B z).2.2
  rw [compactForget]
  convert pf _ (hk.image ci) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,B.c.left_inv (B.sub y.val.property)⟩
  · rintro ⟨y,hy,eq⟩
    have hx : onX X f x ∈ U := eq ▸ (inverse_props B y).1
    let z : part X (f ⁻¹' U) := ⟨⟨x.val,hx⟩,x.property⟩
    have ez : chartBase B X f z = y := by
      apply Subtype.ext
      change (B.c (onX X f x)).val = y.val
      rw [← eq]
      exact (inverse_props B y).2.1
    exact ⟨z,show chartBase B X f z ∈ K from ez.symm ▸ hy,rfl⟩

theorem chartContinuous (cf : Continuous f) : Continuous (chartBase B X f) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_val
  exact B.c.continuousOn.comp_continuous
    (cf.comp continuous_subtype_val.subtype_val) (fun x => B.sub x.val.property)

theorem finitePieces (D : Stratification S X ι) (W : Set P)
    (pf : ∀ K : Set P, IsCompact K → IsCompact (onX X f ⁻¹' K))
    (hc : IsCompact (closure W)) :
    {i | ∃ x : f ⁻¹' W, x.val ∈ (D.piece i).carrier}.Finite := by
  apply (D.locallyFinite.finite_nonempty_inter_compact (pf _ hc)).subset
  rintro i ⟨x,hx⟩
  exact ⟨inclusion D i ⟨x.val,hx⟩,hx,subset_closure x.property⟩

open InteriorInverse Metric

theorem compactBox (hQ : IsBoundaryless Q) (p : P) :
    ∃ U : Set P, IsCompact (closure U) ∧ Nonempty (Box Q p U) := by
  letI : T2Space P := Q.topologicalManifold.hausdorff
  obtain ⟨c,hc,hp⟩ := Q.smoothStructure.property.1.1 p
  let d := ambientChart c
  have hd : p ∈ d.source := by
    refine ⟨hp,?_⟩
    change (c p).val ∈ interior (modelSet q b)
    by_contra hn
    have h : p ∈ boundary Q := ⟨c,hc,hp,(mem_modelFace_iff_not_mem_interior (c p)).2 hn⟩
    rw [hQ] at h
    exact h
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (d.open_target.mem_nhds (d.map_source hd))
  let W := d.source ∩ d ⁻¹' ball (d p) r
  have eq : d '' W = ball (d p) r := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro z hz
    have m := sub (ball_subset_closedBall hz)
    exact ⟨d.symm z,⟨d.map_target m,by simpa [mem_preimage,d.right_inv m] using hz⟩,d.right_inv m⟩
  refine ⟨W,?_,⟨hQ,⟨hd,mem_ball_self hr⟩,d.isOpen_inter_preimage isOpen_ball,c,hc,
    fun _ h => h.1.1,fun j => ball (d p j) r,fun j =>
      ⟨isOpen_ball,convex_iff_ordConnected.mp (convex_ball _ _)⟩,?_⟩⟩
  · have h := (isCompact_closedBall (d p) r).image_of_continuousOn
      (d.continuousOn_symm.mono sub)
    apply h.of_isClosed_subset isClosed_closure
    apply closure_minimal _ h.isClosed
    intro x hx
    exact ⟨d x,ball_subset_closedBall hx.2,d.left_inv hx.1⟩
  · change d '' W = _
    rw [eq,ball_pi _ hr]
    ext z
    simp
end
end JointTopology.SecondIsotopy
namespace JointTopology.SecondIsotopy
open Whitney Control ControlOver SmoothManifolds FiniteRegularityData Set Topology Filter
noncomputable section
universe u v r t
section OpenParts
variable {n m : ℕ} {k l : ModelKind} {M A : Type u} {N C : Type t}
  [TopologicalSpace M] [TopologicalSpace A] [TopologicalSpace N] [TopologicalSpace C]
  {S : Manifold n k M} {L : Manifold n k A}
  {R : Manifold m l N} {J : Manifold m l C}
  {i : A → M} {j : C → N}

structure Pull (L : Manifold n k A) (S : Manifold n k M) (i : A → M) : Prop where
  emb : IsOpenEmbedding i
  down : ∀ x, ∀ c ∈ S.smoothStructure.val, i x ∈ c.source →
    ∃ d ∈ L.smoothStructure.val, x ∈ d.source ∧ (∀ y, d y = c (i y)) ∧ ∀ y, i y ∈ c.source → y ∈ d.source

theorem makePull (S : Manifold n k M) (hi : IsOpenEmbedding i) :
    ∃ L : Manifold n k A, Pull L S i := by
  let atlas : Set (ModelChart n k A) :=
    {c | ∃ h : Nonempty A, ∃ d ∈ S.smoothStructure.val,
      c = (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ i hi h).trans d}
  have ok : IsContDiffAtlas ⊤ atlas := by
    constructor
    · intro x
      obtain ⟨d,hd,hx⟩ := S.smoothStructure.property.1.1 (i x)
      exact ⟨_,⟨⟨x⟩,d,hd,rfl⟩,mem_univ _,hx⟩
    · rintro _ ⟨h,c,hc,rfl⟩ _ ⟨_,d,hd,rfl⟩
      apply contDiffCompatible_of_germs
      · intro x hx hy
        exact LocalCoordinateExtension.precomp (h := i)
          (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc d hd)
            (show i x ∈ c.source from hx.2) hy.2) hi.continuous.continuousAt rfl
      · intro x hx hy
        exact LocalCoordinateExtension.precomp (h := i)
          (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 d hd c hc)
            (show i x ∈ d.source from hx.2) hy.2) hi.continuous.continuousAt rfl
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let L : Manifold n k A := {
    topologicalManifold := ⟨hi.isEmbedding.t2Space,hi.isEmbedding.secondCountableTopology,_,ok.1⟩
    smoothStructure := ⟨_,maximalExtension_isMaximal ok⟩ }
  refine ⟨L,hi,?_⟩
  intro x c hc hx
  exact ⟨_,subset_maximalExtension ok ⟨⟨x⟩,c,hc,rfl⟩,⟨mem_univ _,hx⟩,(fun _ => rfl),fun _ h => ⟨mem_univ _,h⟩⟩

theorem Pull.up (hi : Pull L S i) (x : A) (c : ModelChart n k A)
    (hc : c ∈ L.smoothStructure.val) (hx : x ∈ c.source) :
    ∃ d ∈ S.smoothStructure.val, i x ∈ d.source ∧ ∀ y, d (i y) = c y := by
  letI : Nonempty A := ⟨x⟩
  let e := hi.emb.toOpenPartialHomeomorph i
  have left (y) : e.symm (i y) = y := e.left_inv (mem_univ y)
  refine ⟨e.symm.trans c,?_,⟨e.map_source (mem_univ x),by
    change e.symm (i x) ∈ c.source
    rwa [left]⟩,fun y => congrArg c (left y)⟩
  have he := S.smoothStructure.property.2 _ (maximalExtension_isContDiffAtlas
    S.smoothStructure.property.1) (subset_maximalExtension S.smoothStructure.property.1)
  apply he.subset
  intro b hb
  have aux (y : M) (hy : y ∈ (e.symm.trans c).source) (hy' : y ∈ b.source) :
      ChartContDiffAt ⊤ (e.symm.trans c) b id y ∧ ChartContDiffAt ⊤ b (e.symm.trans c) id y := by
    have yy : i (e.symm y) = y := e.right_inv hy.1
    obtain ⟨d,hd,yd,eq,_⟩ := hi.down (e.symm y) b hb (yy.symm ▸ hy')
    have ev : ∀ᶠ z in 𝓝 y, d (e.symm z) = b z := by
      filter_upwards [e.open_target.mem_nhds hy.1] with z hz
      exact (eq _).trans (congrArg b (e.right_inv hz))
    constructor
    · obtain ⟨U,o,m,F,s,h⟩ := chartContDiffAt_of_compatible
        (L.smoothStructure.property.1.2 c hc d hd) (show e.symm y ∈ c.source from hy.2) yd
      refine ⟨U,o,m,F,s,?_⟩
      filter_upwards [h.comp_tendsto (e.symm.continuousAt hy.1).tendsto,ev] with z h1 h2
      exact h1.trans (congrArg Subtype.val h2)
    · obtain ⟨U,o,m,F,s,h⟩ := chartContDiffAt_of_compatible
        (L.smoothStructure.property.1.2 d hd c hc) yd hy.2
      refine ⟨U,o,by change (b y).val ∈ U; rw [← ev.self_of_nhds]; exact m,F,s,?_⟩
      filter_upwards [h.comp_tendsto (e.symm.continuousAt hy.1).tendsto,ev] with z h1 h2
      exact (congrArg (fun a => F (Subtype.val a)) h2.symm).trans h1
  exact contDiffCompatible_of_germs (fun y h h' => (aux y h h').1)
    (fun y h h' => (aux y h' h).2)

theorem Pull.boundaryless (hi : Pull L S i) (hs : IsBoundaryless S) : IsBoundaryless L := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨c,hc,hx,face⟩
  obtain ⟨d,hd,hy,e⟩ := hi.up x c hc hx
  have bad : i x ∈ boundary S := ⟨d,hd,hy,by rw [e]; exact face⟩
  rw [hs] at bad
  exact bad

variable {f : M → N} {g : A → C}

theorem pullSmooth (hi : Pull L S i) (hj : Pull J R j) (hf : IsSmooth S R f)
    (eq : ∀ x, j (g x) = f (i x)) : IsSmooth L J g := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).1
  have cg : Continuous g := hj.emb.isEmbedding.continuous_iff.mpr
    ((hf_cont.comp hi.emb.continuous).congr fun x => (eq x).symm)
  intro x
  refine ⟨cg.continuousAt,?_⟩
  intro c hc d hd hx hy
  obtain ⟨a,ha,xa,ea⟩ := hi.up x c hc hx
  obtain ⟨b,hb,yb,eb⟩ := hj.up _ d hd hy
  rw [eq] at yb
  obtain ⟨U,o,m,F,s,h⟩ := (hf _).2 a ha b hb xa yb
  refine ⟨U,o,by change (c x).val ∈ U; rw [← ea]; exact m,F,s,?_⟩
  filter_upwards [h.comp_tendsto (hi.emb.continuous.tendsto x)] with y h1
  change F (a (i y)).val = (b (f (i y))).val at h1
  rw [ea,← eq,eb] at h1
  exact h1

theorem pullDeriv (hi : Pull L S i) (hf : IsSmooth S R f)
    (eq : ∀ x, j (g x) = f (i x)) (x : A)
    {a : ModelChart n k M} {b : ModelChart m l N}
    {c : ModelChart n k A} {d : ModelChart m l C}
    (ha : a ∈ S.smoothStructure.val) (xa : i x ∈ a.source)
    (hb : b ∈ R.smoothStructure.val) (yb : f (i x) ∈ b.source)
    (xc : x ∈ c.source) (ea : ∀ y, c y = a (i y)) (eb : ∀ y, d y = b (j y)) :
    chartDerivative c d g x = chartDerivative a b f (i x) := by
  obtain ⟨F,der,ev⟩ := FiniteRegularity.chartDerivative_exists ⊤ le_top a b f _
    ((hf _).2 a ha b hb xa yb)
  apply FiniteRegularity.coordinateDerivative_eq c _ x xc
  refine ⟨F,by rw [ea]; exact der,?_⟩
  filter_upwards [ev.comp_tendsto (hi.emb.continuous.tendsto x)] with y hy
  change F (c y).val = (d (g y)).val
  rw [ea,eb,eq]
  exact hy

theorem pullSub (hi : Pull L S i) (hj : Pull J R j) (hf : IsSmooth S R f)
    (eq : ∀ x, j (g x) = f (i x)) (sub : MapClassData.IsSubmersion S R f) :
    MapClassData.IsSubmersion L J g := by
  intro x
  obtain ⟨a,ha,xa⟩ := S.smoothStructure.property.1.1 (i x)
  obtain ⟨b,hb,yb⟩ := R.smoothStructure.property.1.1 (f (i x))
  obtain ⟨c,hc,xc,ea,_⟩ := hi.down _ a ha xa
  obtain ⟨d,hd,yd,eb,_⟩ := hj.down (g x) b hb (by rw [eq]; exact yb)
  have h := MapClasses.chart_invariants L J g
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) (pullSmooth hi hj hf eq)) x c d hc hd xc yd
  apply h.2.2.mpr
  rw [pullDeriv hi hf eq x ha xa hb yb xc ea eb]
  exact (MapClasses.chart_invariants S R f
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) hf) _ a b ha hb xa yb).2.2.mp (sub _)

end OpenParts

section Parts
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {W : Set M} {L : Manifold n k W}

theorem forgetOpen (X : Set M) (o : IsOpen W) :
    IsOpenEmbedding (forget X W) := by
  have emb : IsEmbedding (forget X W) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding ((Subtype.val : W → M) ∘ (Subtype.val : part X W → W)) from IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  refine ⟨emb,?_⟩
  have eq : range (forget X W) = (Subtype.val : X → M) ⁻¹' W := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.val.property,
      fun h => ⟨⟨⟨x.val,h⟩,x.property⟩,rfl⟩⟩
  rw [eq]
  exact o.preimage continuous_subtype_val

structure Trim (L : Manifold n k W) (A : Stratum S) where
  smooth : Manifold A.dim A.kind (part A.carrier W)
  pull : Pull smooth A.smooth (forget A.carrier W)
  nonempty : (part A.carrier W).Nonempty
  ambient : Pull L S Subtype.val

variable {A : Stratum S} (a : Trim L A)

def Trim.piece : Stratum L where
  carrier := part A.carrier W
  nonempty := a.nonempty
  locallyClosed := A.locallyClosed.preimage continuous_subtype_val
  dim := A.dim
  kind := A.kind
  smooth := a.smooth
  noBoundary := a.pull.boundaryless A.noBoundary
  embedded := by
    have sm : IsSmooth a.smooth L Subtype.val :=
      pullSmooth a.pull a.ambient A.embedded.1 (fun _ => rfl)
    refine ⟨sm,Subtype.val_injective,?_,IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
    intro x
    let y := forget A.carrier W x
    obtain ⟨c,hc,xc⟩ := A.smooth.smoothStructure.property.1.1 y
    obtain ⟨d,hd,yd⟩ := S.smoothStructure.property.1.1 y.val
    obtain ⟨e,he,xe,ec,_⟩ := a.pull.down x c hc xc
    obtain ⟨b,hb,yb,bd,_⟩ := a.ambient.down x.val d hd yd
    apply (MapClasses.chart_invariants a.smooth L Subtype.val
      (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) sm) x e b he hb xe yb).2.1.mpr
    rw [pullDeriv (g := Subtype.val) (j := (Subtype.val : W → M)) a.pull A.embedded.1
      (fun _ => rfl) x hc xc hd yd xe ec bd]
    exact (MapClasses.chart_invariants A.smooth S Subtype.val
      (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) A.embedded.1) y c d hc hd xc yd).2.1.mp
      (A.embedded.2.2.1 y)

abbrev Active {X : Set M} {ι : Type v} (D : Stratification S X ι) (W : Set M) :=
  {i // (part (D.piece i).carrier W).Nonempty}

variable {X : Set M} {ι : Type v} (D : Stratification S X ι)
  (tr : ∀ i : Active D W, Trim L (D.piece i.val))

theorem incUp {i j : Active D W}
    (h : Incident (part X W) (tr i).piece (tr j).piece) :
    Incident X (D.piece i.val) (D.piece j.val) := by
  obtain ⟨ne,x,hx,hX,hc⟩ := h
  have nij : i.val ≠ j.val := fun e => ne (by rw [show i = j from Subtype.ext e])
  refine ⟨fun e => Set.disjoint_left.mp (D.disjoint nij) (show x.val ∈ (D.piece i.val).carrier from hx)
    (by rw [← e]; exact hx),x.val,hx,hX,?_⟩
  exact closure_mono (image_preimage_subset Subtype.val (D.piece j.val).carrier)
    (image_closure_subset_closure_image continuous_subtype_val ⟨x,hc,rfl⟩)

def restricted (o : IsOpen W) (pl : Pull L S Subtype.val)
    [Finite (Active D W)] (tr : ∀ i : Active D W, Trim L (D.piece i.val)) :
    Stratification L (part X W) (Active D W) where
  noBoundary := pl.boundaryless D.noBoundary
  locallyClosed := D.locallyClosed.preimage continuous_subtype_val
  piece i := (tr i).piece
  cover := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact D.cover.subset (mem_iUnion.mpr ⟨i.val,hi⟩)
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover.symm.subset (show x.val ∈ X from hx))
      exact ⟨⟨i,x,hi⟩,hi⟩
  disjoint := fun i j e => (D.disjoint (fun h => e (Subtype.ext h))).preimage Subtype.val
  locallyFinite := locallyFinite_of_finite _
  frontier := by
    intro i j h
    obtain ⟨sub,lt⟩ := D.frontier _ _ (incUp D tr h)
    refine ⟨?_,lt⟩
    intro x hx
    obtain ⟨⟨hX,hc⟩,hne⟩ := sub (show x.val ∈ _ from hx)
    refine ⟨⟨hX,?_⟩,hne⟩
    change x ∈ closure ((Subtype.val : W → M) ⁻¹' (D.piece j.val).carrier)
    exact pl.emb.isOpenMap.preimage_closure_subset_closure_preimage hc
end Parts

section Derivatives
open FiniteRegularity (chartDerivative_comp chartDerivative_id derivative_cocycle)
variable {n m : ℕ} {k l : ModelKind} {M A N C : Type u}
  [TopologicalSpace M] [TopologicalSpace A] [TopologicalSpace N] [TopologicalSpace C]
  {S : Manifold n k M} {L : Manifold n k A}
  {R : Manifold m l N} {J : Manifold m l C}
  {i : A → M} {j : C → N}

theorem Pull.smooth (hi : Pull L S i) : IsSmooth L S i := by
  intro x
  refine ⟨hi.emb.continuous.continuousAt,?_⟩
  intro c hc d hd hx hy
  obtain ⟨e,he,xe,eq,_⟩ := hi.down _ d hd hy
  have h := chartContDiffAt_of_compatible (L.smoothStructure.property.1.2 c hc e he) hx xe
  obtain ⟨U,o,m,F,s,ev⟩ := h
  refine ⟨U,o,m,F,s,?_⟩
  filter_upwards [ev] with y hy'
  exact hy'.trans (congrArg Subtype.val (eq y))

theorem Pull.bij (hi : Pull L S i) (x : A)
    {c : ModelChart n k A} {d : ModelChart n k M}
    (hc : c ∈ L.smoothStructure.val) (hx : x ∈ c.source)
    (hd : d ∈ S.smoothStructure.val) (hy : i x ∈ d.source) :
    Function.Bijective (chartDerivative c d i x) := by
  obtain ⟨e,he,xe,eq,_⟩ := hi.down _ d hd hy
  have h : chartDerivative c d i x = chartDerivative c e id x := by
    obtain ⟨F,der,ev⟩ := FiniteRegularity.chartDerivative_exists ⊤ le_top c e id x
      (chartContDiffAt_of_compatible (L.smoothStructure.property.1.2 c hc e he) hx xe)
    apply FiniteRegularity.coordinateDerivative_eq c _ x hx
    refine ⟨F,der,?_⟩
    filter_upwards [ev] with y hy'
    exact hy'.trans (congrArg Subtype.val (eq y))
  rw [h]
  have a := derivative_cocycle ⊤ le_top _ L.smoothStructure.property.1 c e c hc he hc x hx xe hx
  have b := derivative_cocycle ⊤ le_top _ L.smoothStructure.property.1 e c e he hc he x xe hx xe
  rw [chartDerivative_id c x hx] at a
  rw [chartDerivative_id e x xe] at b
  exact Function.bijective_iff_has_inverse.mpr ⟨chartDerivative e c id x,
    fun v => DFunLike.congr_fun a.symm v,fun v => DFunLike.congr_fun b.symm v⟩

abbrev chosen (S : Manifold n k M) (x : M) :=
  Classical.choose (S.smoothStructure.property.1.1 x)

theorem valid (S : Manifold n k M) (x : M) :
    chosen S x ∈ S.smoothStructure.val ∧ x ∈ (chosen S x).source :=
  Classical.choose_spec (S.smoothStructure.property.1.1 x)

def differential (S : Manifold n k M) (R : Manifold m l N) (f : M → N) (x : M) :=
  chartDerivative (chosen S x) (chosen R (f x)) f x

theorem Pull.iso (hi : Pull L S i) (x : A) :
    Function.Bijective (differential L S i x) :=
  hi.bij x (valid L x).1 (valid L x).2 (valid S _).1 (valid S _).2

theorem kernelChange (hi : Pull L S i) (hj : Pull J R j)
    {f : M → N} {g : A → C} (hf : IsSmooth S R f) (hg : IsSmooth L J g)
    (eq : ∀ x, j (g x) = f (i x)) (x : A) (v : Euclidean n) :
    differential L J g x v = 0 ↔
      differential S R f (i x) (differential L S i x v) = 0 := by
  let c := chosen R (f (i x))
  have hy : j (g x) ∈ c.source := by rw [eq]; exact (valid R _).2
  have a := chartDerivative_comp ⊤ le_top (chosen L x) (chosen J (g x)) c g j x
    (valid L x).2 (hg x).1 ((hg x).2 _ (valid L x).1 _ (valid J _).1 (valid L x).2 (valid J _).2)
    ((hj.smooth _).2 _ (valid J _).1 c (valid R _).1 (valid J _).2 hy)
  have b := chartDerivative_comp ⊤ le_top (chosen L x) (chosen S (i x)) c i f x
    (valid L x).2 (hi.smooth x).1
    ((hi.smooth x).2 _ (valid L x).1 _ (valid S _).1 (valid L x).2 (valid S _).2)
    ((hf _).2 _ (valid S _).1 c (valid R _).1 (valid S _).2 (valid R _).2)
  rw [show j ∘ g = f ∘ i from funext eq, b] at a
  have inj := (hj.bij (g x) (valid J _).1 (valid J _).2 (valid R (f (i x))).1 hy).1
  change _ ↔ ((chartDerivative (chosen S (i x)) c f (i x)).comp
    (differential L S i x)) v = 0
  unfold differential
  rw [a,ContinuousLinearMap.comp_apply,map_eq_zero_iff _ inj]
end Derivatives

section Planes
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {W : Set M} {L : Manifold n k W}
  {R : Manifold m l N} {V : Set N} {J : Manifold m l V}
  {A B : Stratum S} {H : Stratum R} (a : Trim L A) (b : Trim L B)
  {c : ModelChart n k W} {d : ModelChart n k M}
  (hd : d ∈ S.smoothStructure.val) (eq : ∀ y : W, d y.val = c y)

abbrev Trim.orig (x : a.piece.carrier) : A.carrier := forget A.carrier W x

abbrev ambientD (A : Stratum S) (c : ModelChart n k M) (x : A.carrier) :=
  chartDerivative (chosen A.smooth x) c Subtype.val x

include hd eq in
theorem Trim.inclusionDerivative (x : a.piece.carrier) (xd : x.val.val ∈ d.source)
    (v : Euclidean A.dim) :
    ambientD a.piece c x v = ambientD A d (a.orig x)
      (differential a.piece.smooth A.smooth a.orig x v) := by
  have hi : Pull a.piece.smooth A.smooth a.orig := a.pull
  have h := FiniteRegularity.chartDerivative_comp ⊤ le_top
    (chosen a.piece.smooth x) (chosen A.smooth (a.orig x)) d a.orig Subtype.val x
    (valid _ _).2 (hi.smooth x).1 ((hi.smooth x).2 _ (valid _ _).1 _ (valid _ _).1
      (valid _ _).2 (valid _ _).2)
    ((A.embedded.1 _).2 _ (valid _ _).1 d hd (valid _ _).2 xd)
  have he : ambientD a.piece c x =
      chartDerivative (chosen a.piece.smooth x) d (Subtype.val ∘ a.orig) x := by
    unfold ambientD chartDerivative
    congr 1
    exact funext fun y => congrArg Subtype.val (eq y.val).symm
  rw [he,h]
  rfl

include hd eq in
theorem Trim.tangent (x : a.piece.carrier) (hx : x.val.val ∈ d.source) :
    tangentPlane c a.piece x = tangentPlane d A (a.orig x) := by
  have hi : Pull a.piece.smooth A.smooth a.orig := a.pull
  unfold tangentPlane
  apply congrArg (fun Z : Submodule ℝ (Euclidean n) =>
    Z.map (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap)
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,(a.inclusionDerivative hd eq x hx v).symm⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (hi.iso x).2 v
    exact ⟨w,a.inclusionDerivative hd eq x hx w⟩

include hd eq in
theorem Trim.fiber (h : Trim J H) {f : A.carrier → H.carrier}
    {g : a.piece.carrier → h.piece.carrier} (hf : IsSmooth A.smooth H.smooth f)
    (hg : IsSmooth a.piece.smooth h.piece.smooth g) (comm : ∀ x, h.orig (g x) = f (a.orig x))
    (x : a.piece.carrier) (hx : x.val.val ∈ d.source) :
    fiberPlane c a.piece h.piece g x = fiberPlane d A H f (a.orig x) := by
  have hi : Pull a.piece.smooth A.smooth a.orig := a.pull
  have hj : Pull h.piece.smooth H.smooth h.orig := h.pull
  unfold fiberPlane
  apply congrArg (fun Z : Submodule ℝ (Euclidean n) =>
    Z.map (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap)
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,(kernelChange hi hj hf hg comm x v).mp hv,(a.inclusionDerivative hd eq x hx v).symm⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := (hi.iso x).2 v
    exact ⟨w,(kernelChange hi hj hf hg comm x w).mpr hv,a.inclusionDerivative hd eq x hx w⟩

theorem planeLimit_eq {p q : ℕ → Plane n} {K : Plane n}
    (h : PlaneLimit p K) (e : p =ᶠ[atTop] q) : PlaneLimit q K :=
  Tendsto.congr' (e.fun_comp fun Z : Plane n => Z.starProjection) h

theorem trimWhitney {X : Set M} {ι : Type v} (D : Stratification S X ι)
    (o : IsOpen W) (pl : Pull L S Subtype.val)
    [Finite (Active D W)] (tr : ∀ i : Active D W, Trim L (D.piece i.val))
    (wh : IsWhitney D) : IsWhitney (restricted D o pl tr) := by
  intro i j inc x c hc hx
  obtain ⟨d,hd,xd,eq⟩ := pl.up _ c hc hx
  obtain ⟨wa,wb⟩ := wh _ _ (incUp D tr inc) ((tr i).orig x) d hd xd
  have lim (y : ℕ → (tr j).piece.carrier) (K : Plane n)
      (h : TangentLimit c (tr j).piece x.val y K) :
      TangentLimit d (D.piece j.val) x.val.val ((tr j).orig ∘ y) K := by
    have ht := (continuous_subtype_val.tendsto x.val).comp h.1
    refine ⟨ht,planeLimit_eq h.2 ?_⟩
    filter_upwards [ht.eventually (d.open_source.eventually_mem xd)] with t ht'
    exact (tr j).tangent hd eq _ ht'
  constructor
  · intro y K h
    exact ((tr i).tangent hd eq x xd).le.trans (wa _ K (lim y K h))
  · intro y K h z hz ℓ hℓ
    apply wb _ K (lim y K h) ((tr i).orig ∘ z) ((continuous_subtype_val.tendsto x.val).comp hz) ℓ
    apply planeLimit_eq hℓ
    apply Eventually.of_forall
    intro t
    change secant c (z t).val (y t).val = secant d (z t).val.val (y t).val.val
    simp only [secant,coords,eq]
end Planes

open BoxFlow
variable {n m q : ℕ} {k l b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N} {X : Set M} {Y : Set N}
  {ι : Type v} {κ : Type r} {P : Type t} [TopologicalSpace P]
  {Q : Manifold q b P} {p : P} {U : Set P}
  (D : Stratification S X ι) (E : Stratification R Y κ)
  {g : M → N} (hg : MapsTo g X Y) (G : Along D E (MapsTo.restrict g X Y hg))
  {F : N → P}

theorem trims {W : Set M} {L : Manifold n k W} (o : IsOpen W)
    (pl : Pull L S Subtype.val) :
    Nonempty (∀ i : Active D W, Trim L (D.piece i.val)) := by
  have h (i : Active D W) : Nonempty (Trim L (D.piece i.val)) := by
    obtain ⟨A,hA⟩ := makePull (D.piece i.val).smooth (forgetOpen _ o)
    exact ⟨A,hA,i.property,pl⟩
  exact ⟨fun i => Classical.choice (h i)⟩

theorem cutCharts {W : Set M} {L : Manifold n k W} (o : IsOpen W)
    (pl : Pull L S Subtype.val) [Finite (Active D W)]
    (tr : ∀ i : Active D W, Trim L (D.piece i.val)) :
    CutCharts D W (restricted D o pl tr) :=
  ⟨fun x c hc hx => by
    obtain ⟨d,hd,h,e,_⟩ := pl.down x c hc hx
    exact ⟨d,hd,h,e⟩,fun i hi => ⟨⟨i,hi⟩,fun _ => Iff.rfl⟩⟩

section Over
variable {W : Set M} {V : Set N} {L : Manifold n k W} {J : Manifold m l V}
  (o : IsOpen W) (o' : IsOpen V) (pl : Pull L S Subtype.val) (pj : Pull J R Subtype.val)
  [Finite (Active D W)] [Finite (Active E V)]
  (tr : ∀ i : Active D W, Trim L (D.piece i.val))
  (ur : ∀ i : Active E V, Trim J (E.piece i.val))
  (kappa : part X W → part Y V)
  (comm : ∀ x, (kappa x).val.val = g x.val.val)

include comm in
theorem starActive (i : Active D W) : (part (E.piece (G.star i.val)).carrier V).Nonempty := by
  obtain ⟨x,hx⟩ := i.property
  let y := inclusion D i.val (forget _ W ⟨x,hx⟩)
  let t : part X W := ⟨x,y.property⟩
  refine ⟨(kappa t).val,?_⟩
  change (kappa t).val.val ∈ (E.piece (G.star i.val)).carrier
  rw [comm]
  exact (show (G.restr i.val (forget _ W ⟨x,hx⟩)).val = g t.val.val from
    G.agrees i.val _ ) ▸ (G.restr i.val (forget _ W ⟨x,hx⟩)).property

def starCut (i : Active D W) : Active E V :=
  ⟨G.star i.val,starActive D E hg G kappa comm i⟩

def pieceCut (i : Active D W) :
    (tr i).piece.carrier → (ur (starCut D E hg G kappa comm i)).piece.carrier := fun x =>
  let t : part X W := ⟨x.val,(inclusion D i.val ((tr i).orig x)).property⟩
  ⟨(kappa t).val,by
    change (kappa t).val.val ∈ (E.piece (G.star i.val)).carrier
    rw [comm]
    exact (show (G.restr i.val ((tr i).orig x)).val = g t.val.val from G.agrees i.val _) ▸
      (G.restr i.val ((tr i).orig x)).property⟩

theorem cutComm (i : Active D W) (x : (tr i).piece.carrier) :
    (ur (starCut D E hg G kappa comm i)).orig (pieceCut D E hg G tr ur kappa comm i x) =
      G.restr i.val ((tr i).orig x) := by
  apply Subtype.ext
  rw [G.agrees]
  exact comm ⟨x.val,(inclusion D i.val ((tr i).orig x)).property⟩

def cutAlong : Along (restricted D o pl tr) (restricted E o' pj ur) kappa where
  star := starCut D E hg G kappa comm
  restr := pieceCut D E hg G tr ur kappa comm
  agrees _ _ := rfl
  smooth i := pullSmooth (tr i).pull (ur (starCut D E hg G kappa comm i)).pull
    (G.smooth i.val) (cutComm D E hg G tr ur kappa comm i)

theorem cutSub (sub : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth
      (E.piece (G.star i)).smooth (G.restr i)) :
    let H := cutAlong D E hg G o o' pl pj tr ur kappa comm
    ∀ i, MapClassData.IsSubmersion (tr i).piece.smooth
      (ur (H.star i)).piece.smooth (H.restr i) := by
  intro H i
  exact pullSub (tr i).pull (ur (H.star i)).pull (G.smooth i.val)
    (cutComm D E hg G tr ur kappa comm i) (sub i.val)

theorem cutThom
    (thom : ∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, x.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
          (G.restr i) (G.restr j) x) :
    let H := cutAlong D E hg G o o' pl pj tr ur kappa comm
    ∀ i j, Incident (part X W) (tr i).piece (tr j).piece →
      ∀ x : (tr i).piece.carrier, ∀ c ∈ L.smoothStructure.val, x.val ∈ c.source →
      ConditionAf c (tr i).piece (tr j).piece (ur (H.star i)).piece (ur (H.star j)).piece
        (H.restr i) (H.restr j) x := by
  intro H i j inc x c hc hx y K lim hK
  obtain ⟨d,hd,xd,eq⟩ := pl.up _ c hc hx
  have ht := (continuous_subtype_val.tendsto x.val).comp lim
  have trans (a : Active D W) (z : (tr a).piece.carrier) (hz : z.val.val ∈ d.source) :=
    (tr a).fiber hd eq (ur (H.star a)) (G.smooth a.val) (H.smooth a)
      (cutComm D E hg G tr ur kappa comm a) z hz
  refine (trans i x xd).le.trans (thom _ _ (incUp D tr inc) ((tr i).orig x) d hd xd
    ((tr j).orig ∘ y) K ht (planeLimit_eq hK ?_))
  filter_upwards [ht.eventually (d.open_source.eventually_mem xd)] with t ht'
  exact trans j _ ht'
end Over

def cutBase (F : N → P) (U : Set P) : (F ⁻¹' U) → U := fun y => ⟨F y.val,y.property⟩

set_option maxHeartbeats 2200000 in
theorem secondIsotopy : statement.{u,v,r,t} := by
  intro n m k l M N _ _ S R X Y ι κ D E g hg G cx cy wd we sg subg thom
    q b P _ Q hQ f sf subf pg pf
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (sg x).1
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (sf x).1
  have cg' : Continuous (MapsTo.restrict g X Y hg) :=
    (cg.comp continuous_subtype_val).subtype_mk _
  have fam := targetFamily E hQ sf subf
  have fam' := sourceFamily D E G cg' subg fam
  refine ⟨fam',fam,?_⟩
  intro p
  obtain ⟨U,hU,⟨B⟩⟩ := compactBox hQ p
  let W := (f ∘ g) ⁻¹' U
  let V := f ⁻¹' U
  have ow : IsOpen W := B.opened.preimage (cf.comp cg)
  have ov : IsOpen V := B.opened.preimage cf
  have pfg : ∀ K : Set P, IsCompact K → IsCompact (onX X (f ∘ g) ⁻¹' K) :=
    fun K hK => pg _ (pf K hK)
  letI : Finite (Active D W) := (finitePieces D U pfg hU).to_subtype
  letI : Finite (Active E V) := (finitePieces E U (f := f) pf hU).to_subtype
  obtain ⟨L,pl⟩ := makePull S ow.isOpenEmbedding_subtypeVal
  obtain ⟨J,pj⟩ := makePull R ov.isOpenEmbedding_subtypeVal
  obtain ⟨T,pt⟩ := makePull Q B.opened.isOpenEmbedding_subtypeVal
  obtain ⟨tr⟩ := trims D ow pl
  obtain ⟨ur⟩ := trims E ov pj
  let C := restricted D ow pl tr
  let H := restricted E ov pj ur
  let K := between hg f U
  have comm : ∀ x, (K x).val.val = g x.val.val := fun _ => rfl
  let G' := cutAlong D E hg G ow ov pl pj tr ur K comm
  have sm : IsSmooth L J (overMap g f U) := pullSmooth pl pj sg (fun _ => rfl)
  have sbase : IsSmooth J T (cutBase f U) := pullSmooth pj pt sf (fun _ => rfl)
  have sb : ∀ i, MapClassData.IsSubmersion (H.piece i).smooth T
      (fun y => cutBase f U y.val) := by
    intro i
    exact pullSub (ur i).pull pt (fam.2.2 i.val).1 (fun _ => rfl) (subf i.val)
  obtain ⟨d,hd,_,ed,dom⟩ := pt.down ⟨p,B.center⟩ B.c B.chart (B.sub B.center)
  have all : ∀ x, x ∈ d.source := fun x => dom x (B.sub x.property)
  refine ⟨U,square D E B hg C H fam fam' (cutCharts D ow pl tr)
    (cutCharts E ov pj ur) ?_⟩
  intro j
  exact simultaneous C H (overMap g f U) (overMaps hg) G'
    (cx.preimage continuous_subtype_val) (cy.preimage continuous_subtype_val)
    (trimWhitney D ow pl tr wd) (trimWhitney E ov pj ur we) sm
    (cutSub D E hg G ow ov pl pj tr ur K comm subg)
    (cutThom D E hg G ow ov pl pj tr ur K comm thom)
    (pt.boundaryless hQ) (cutBase f U) sbase sb (properOver (F := f) (U := U) hg pg)
    d hd all (rect B) (rect_open B) (rect_convex B)
    (chartBase B Y f) (fun y => congrArg Subtype.val (ed (cutBase f U y.val)).symm)
    (chartContinuous (X := Y) B cf) (properChart (X := Y) (f := f) B pf) (direction j)
end
end JointTopology.SecondIsotopy
