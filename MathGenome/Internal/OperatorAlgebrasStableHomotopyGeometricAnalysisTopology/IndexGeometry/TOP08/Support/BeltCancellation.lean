import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WhitneyDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BeltCancellation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12 CategoryTheory
namespace IndexGeometry.TOP08.Belt
open PositionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem homotopy_loops {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f.Homotopy g) (hg : IsoOnLoops g) : IsoOnLoops f := by
  intro x
  let e := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso h)
  let a := e.app (FundamentalGroupoid.mk x)
  have eq : ⇑(FundamentalGroup.map f x) =
      a.symm.conj ∘ ⇑(FundamentalGroup.map g x) := by
    funext b
    apply End.homEquiv.injective
    change (FundamentalGroupoid.map f).map b.asHom =
      a.hom ≫ (FundamentalGroupoid.map g).map b.asHom ≫ a.inv
    rw [← Category.assoc, show a.hom ≫ (FundamentalGroupoid.map g).map b.asHom =
      (FundamentalGroupoid.map f).map b.asHom ≫ a.hom from (e.hom.naturality b.asHom).symm,
      Category.assoc, a.hom_inv_id, Category.comp_id]
  rw [eq]
  exact a.symm.conj.bijective.comp (hg x)

theorem equivalence_loops {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) : IsoOnLoops h.toFun := by
  intro x
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  exact End.homEquiv.symm.bijective.comp ((E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).comp End.homEquiv.bijective)

variable {L : Manifold} {q r : ℕ}
theorem union_closed (B : Fin r → Sphere L q) : IsClosed (unionOf B) := by
  apply isClosed_iUnion_of_finite
  intro i
  obtain ⟨e⟩ := (B i).sphere
  let := e.symm.compactSpace
  exact (isCompact_range (B i).embedded.1.1.continuous).isClosed

theorem union_inside (B : Fin r → Sphere L q) : unionOf B ⊆ L.model.interior L :=
  iUnion_subset (fun i => (B i).inside)

open Avoidance SmoothManifolds.TransverseHomotopyData SmoothManifolds.TransverseHomotopy
open private segmentSpace halfModel intervalCharts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_1

local instance segCharts : ChartedSpace (SmoothManifolds.ModelData.ModelSpace 1 .halfSpace) unitInterval := intervalCharts
private theorem endpoints : segmentSpace.model.boundary segmentSpace ⊆
    ({0,1} : Set unitInterval) := by
  intro (x : unitInterval) hx
  by_contra h
  have h0 : 0 < x.val := lt_of_le_of_ne x.property.1 (fun he => h (.inl (Subtype.ext he.symm)))
  have h1 : x.val < 1 := lt_of_le_of_ne x.property.2 (fun he => h (.inr (Subtype.ext he)))
  apply (segmentSpace.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp _ hx
  have hc : chartAt _ x = intervalLeftChart ∨ chartAt _ x = intervalRightChart :=
    intervalCharts.chart_mem_atlas x
  apply mem_interior_iff_mem_nhds.mpr
  change range halfModel ∈ 𝓝 (halfModel (chartAt (SmoothManifolds.ModelData.ModelSpace 1 .halfSpace) x x))
  have pos : 0 < (halfModel (chartAt (SmoothManifolds.ModelData.ModelSpace 1 .halfSpace) x x)) 0 := by
    rcases hc with hc|hc <;> rw [hc]
    · exact h0
    · exact sub_pos.mpr h1
  exact Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply (0 : Fin 1))).mem_nhds pos)
    (fun y hy => ⟨⟨y,show 0 ≤ y 0 from le_of_lt hy⟩,rfl⟩)

theorem loop_surj (B : Fin r → Sphere L q) (hq : q + 2 ≤ L.dim)
    (x : ↥((unionOf B)ᶜ)) :
    Function.Surjective (FundamentalGroup.map (incl (unionOf B)ᶜ) x) := by
  let S := unionOf B
  let i := incl Sᶜ
  let e : FundamentalGroup (↥(Sᶜ)) x ≃ Path.Homotopic.Quotient x x := End.homEquiv
  let d : FundamentalGroup L x.val ≃ Path.Homotopic.Quotient x.val x.val := End.homEquiv
  let f := fun a : Path.Homotopic.Quotient x x => a.map i
  change Function.Surjective (d.symm ∘ f ∘ e)
  apply d.symm.surjective.comp
  refine Function.Surjective.comp ?_ e.surjective
  intro a
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨H,cH,h0,fixH,_,sm⟩ := boundaryPath L univ isOpen_univ p p.continuous (subset_univ _)
  let g := fun t => H (1,t)
  have dg := (GEO12.Support.AtlasComparison.maps segmentSpace L g).mpr sm
  let C : Set unitInterval := {0,1}
  have g0 : g 0 = x.val := (fixH 1).1.trans p.source
  have g1 : g 1 = x.val := (fixH 1).2.trans p.target
  have dis : Disjoint C (g ⁻¹' S) := by
    apply disjoint_left.mpr
    intro t ht
    change g t ∉ S
    rcases (show t = 0 ∨ t = 1 from ht) with rfl|rfl
    · rw [g0]; exact x.property
    · rw [g1]; exact x.property
  have low : AvoidanceSpec.LowDimensional segmentSpace L S := by
    refine ⟨r,fun j => (B j).toStratum,rfl,fun j => ?_⟩
    change 1 + (B j).domain.dim < L.dim
    rw [(B j).dim]
    omega
  let _ : CompactSpace segmentSpace := inferInstanceAs (CompactSpace unitInterval)
  obtain ⟨J,j,_,av⟩ := smoothAvoidance segmentSpace L S low (union_closed B)
    (union_inside B) g C univ dg ((finite_singleton (1 : unitInterval)).insert 0).isClosed
    endpoints dis isOpen_univ (subset_univ _)
  let u : Path x.val x.val := ⟨⟨g,cH.comp (continuous_const.prodMk continuous_id)⟩,g0,g1⟩
  let v : Path x x := {
    toFun := fun t => ⟨J (1,t),av t⟩
    continuous_toFun := (j.1.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    source' := Subtype.ext ((j.2.2.1 1 0 (.inl rfl)).trans g0)
    target' := Subtype.ext ((j.2.2.1 1 1 (.inr rfl)).trans g1) }
  have h : p.Homotopic u := by
    refine ⟨⟨⟨⟨H,cH⟩,h0,fun _ => rfl⟩,?_⟩⟩
    intro t z hz
    rcases (show z = 0 ∨ z = 1 from hz) with rfl|rfl
    · exact (fixH t).1
    · exact (fixH t).2
  have k : u.Homotopic (v.map i.continuous) :=
    ⟨⟨⟨⟨J,j.1⟩,j.2.1,fun _ => rfl⟩,fun t z hz => j.2.2.1 t z hz⟩⟩
  exact ⟨.mk v,Path.Homotopic.Quotient.eq.mpr (h.trans k).symm⟩

theorem loop_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y,Z)) (f : C(X,Y)) (x : X) :
    ⇑(FundamentalGroup.map (g.comp f) x) =
      ⇑(FundamentalGroup.map g (f x)) ∘ ⇑(FundamentalGroup.map f x) := by
  funext b
  apply End.homEquiv.injective
  exact Path.Homotopic.Quotient.map_comp (p := b.asHom) (g := g) (f := f)

theorem IsoOnLoops.comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y,Z)} {f : C(X,Y)} (hg : IsoOnLoops g) (hf : IsoOnLoops f) :
    IsoOnLoops (g.comp f) := by
  intro x
  rw [loop_comp]
  exact (hg _).comp (hf x)

theorem prove_complement : complement := by
  intro M L _ W _ q r P _ hq hd hi
  have high : ComplementSpec.HighCodimension M (unionOf P.old) := by
    refine ⟨r,fun j => (P.old j).toStratum,rfl,fun j => ?_⟩
    change (P.old j).domain.dim + 3 ≤ M.dim
    rw [(P.old j).dim,P.level]
    omega
  obtain ⟨pc,iso⟩ := (Complement.complementPiOne M _ high (union_closed P.old)
    (union_inside P.old)).1
  have old : IsoOnLoops (incl (unionOf P.old)ᶜ) := iso
  have total := homotopy_loops P.track (hi.comp
    (old.comp (equivalence_loops P.radial.toHomotopyEquiv)))
  have both (x : ↥((unionOf P.belts)ᶜ)) :
      Function.Bijective (FundamentalGroup.map (incl (unionOf P.belts)ᶜ) x) ∧
      Function.Bijective (FundamentalGroup.map P.upper x.val) := by
    have h := total x
    rw [loop_comp] at h
    have s := loop_surj P.belts (by omega) x
    refine ⟨⟨fun _ _ e => h.1 (congrArg (FundamentalGroup.map P.upper x.val) e),s⟩,
      ?_,fun b => ?_⟩
    · intro u v e
      obtain ⟨a,rfl⟩ := s u
      obtain ⟨b,rfl⟩ := s v
      rw [show a = b from h.1 e]
    · obtain ⟨a,ha⟩ := h.2 b
      exact ⟨_,ha⟩
  exact ⟨⟨P.radial.symm.surjective.pathConnectedSpace P.radial.symm.continuous,
    fun x => (both x).1⟩, fun x => (both x).2⟩

open IndexGeometry.TOP08.Geometry in
theorem incoming_iso {base : IncomingManifold} (C : MarkedCobordism base)
    (h : IsHCobordism C) : IsoOnLoops
      (⟨C.incoming.incl,C.incoming.embedding.1.1.continuous⟩ : C(base.M,C.W)) := by
  obtain ⟨e,he⟩ := h.1
  have eq : (⟨C.incoming.incl,C.incoming.embedding.1.1.continuous⟩ : C(base.M,C.W)) =
      e.toFun := ContinuousMap.ext (fun x => (he x).symm)
  rw [eq]
  exact equivalence_loops e

theorem reflect_null {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} {x : X} (hf : Function.Injective (FundamentalGroup.map f x))
    (γ : Path x x) (h : (γ.map f.continuous).Homotopic (.refl _)) :
    γ.Homotopic (.refl _) := by
  have e : FundamentalGroup.fromPath (.mk γ) =
      FundamentalGroup.fromPath (.mk (Path.refl x)) :=
    hf (End.homEquiv.injective (Path.Homotopic.Quotient.eq.mpr h))
  exact Path.Homotopic.Quotient.eq.mp (congrArg End.homEquiv e)

/-- Nullity of the inner boundary of a collar, once its image in W
has been contracted. No transversality of a spanning disk to belts. -/
theorem fill_inner {M L : Manifold} [ConnectedSpace M] {W : Type} [TopologicalSpace W]
    {q r : ℕ} (P : Passage M L W q r) (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (hi : IsoOnLoops P.incoming) {c : ↥((unionOf P.belts)ᶜ)} (γ : Path c c)
    (h : ((γ.map (incl (unionOf P.belts)ᶜ).continuous).map P.upper.continuous).Homotopic
      (.refl _)) : γ.Homotopic (.refl _) := by
  obtain ⟨⟨_,a⟩,b⟩ := prove_complement P hn hq hd hi
  exact reflect_null (f := incl (unionOf P.belts)ᶜ) (a c).1 γ
    (reflect_null (f := P.upper) (b c).1 _ h)

local notation "I" => unitInterval

private theorem on_sheet {x y : L} (A : Sphere L q) (α : Path x y)
    (ha : range α ⊆ range A.incl) :
    ∃ u : C(I,A.domain), ∀ t, A.incl (u t) = α t := by
  choose u hu using fun t => ha (mem_range_self (f := α) t)
  have eq : A.incl ∘ u = α := funext hu
  exact ⟨⟨u,A.embedded.2.continuous_iff.mpr (eq.symm ▸ α.continuous)⟩,hu⟩

theorem labelled_arcs {W : Type} [TopologicalSpace W] {j : C(L,W)}
    {A : Sphere L q} {B : Sphere L r} {x y : L} (h : SameLabel j A B x y)
    (α β : Path x y) (ha : range α ⊆ range A.incl) (hb : range β ⊆ range B.incl) :
    (α.map j.continuous).Homotopic (β.map j.continuous) := by
  obtain ⟨D,top,sc,p,hp,a,b,pa,pb,m⟩ := h
  obtain ⟨u,hu⟩ := on_sheet A α ha
  obtain ⟨v,hv⟩ := on_sheet B β hb
  have same (t : I) (ht : t ∈ ({0,1} : Set I)) : a (u t) = b (v t) := by
    have e : α t = β t ∧ α t ∈ ({x,y} : Set L) := by
      rcases (show t = 0 ∨ t = 1 from ht) with rfl|rfl
      · rw [α.source,β.source]; exact ⟨rfl,.inl rfl⟩
      · rw [α.target,β.target]; exact ⟨rfl,.inr rfl⟩
    obtain ⟨s,t',es,et,E⟩ := m _ e.2
    rw [A.embedded.2.injective ((hu t).trans es.symm),
      B.embedded.2.injective (((hv t).trans e.1.symm).trans et.symm),E]
  let l : Path (a (u 0)) (a (u 1)) := ⟨a.comp u,rfl,rfl⟩
  let k : Path (a (u 0)) (a (u 1)) := ⟨b.comp v,(same 0 (.inl rfl)).symm,
    (same 1 (.inr rfl)).symm⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic l k
  have left (t : I) : p (l t) = j (α t) :=
    (congrFun pa (u t)).trans (congrArg j (hu t))
  have right (t : I) : p (k t) = j (β t) :=
    (congrFun pb (v t)).trans (congrArg j (hv t))
  refine ⟨⟨⟨⟨p ∘ H,hp.continuous.comp H.continuous⟩,?_,?_⟩,?_⟩⟩
  · exact fun t => (congrArg p (H.apply_zero t)).trans (left t)
  · exact fun t => (congrArg p (H.apply_one t)).trans (right t)
  · exact fun s t ht => (congrArg p (H.eq_fst s ht)).trans (left t)

theorem labelled_null {W : Type} [TopologicalSpace W] {j : C(L,W)}
    {A : Sphere L q} {B : Sphere L r} {x y : L} (h : SameLabel j A B x y)
    (α β : Path x y) (ha : range α ⊆ range A.incl) (hb : range β ⊆ range B.incl) :
    ((α.trans β.symm).map j.continuous).Homotopic (.refl _) := by
  rw [Path.map_trans,← Path.map_symm]
  exact ((labelled_arcs h α β ha hb).hcomp (.refl _)).trans (.trans_symm _)

theorem free_null {X : Type} [TopologicalSpace X] {x y : X}
    {α : Path x x} {β : Path y y} (F : α.toContinuousMap.Homotopy β.toContinuousMap)
    (h : ∀ t, F (t,0) = F (t,1)) (hb : β.Homotopic (.refl _)) :
    α.Homotopic (.refl _) := by
  let δ : Path x y := (F.evalAt 0).cast α.source.symm β.source.symm
  have square : (α.trans δ).Homotopic (δ.trans β) := by
    have s := Path.Homotopic.map_trans_evalAt F Path.id
    apply Path.Homotopic.Quotient.eq.mp
    apply eq_of_heq
    refine HEq.trans (Path.Homotopic.hpath_hext (p₁ := α.trans δ)
      (p₂ := (Path.id.map α.continuous).trans (F.evalAt 1)) ?_)
      (HEq.trans (heq_of_eq (Path.Homotopic.Quotient.eq.mpr s))
        (Path.Homotopic.hpath_hext (p₂ := δ.trans β) ?_))
    · intro t
      rw [Path.trans_apply,Path.trans_apply]
      split
      · rfl
      · exact h _
    · intro t
      rw [Path.trans_apply,Path.trans_apply]
      split <;> rfl
  have e := (square.trans ((Path.Homotopic.refl δ).hcomp hb)).trans (.trans_refl δ)
  exact (((Path.Homotopic.trans_refl α).symm.trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_symm δ).symm)).trans
    (Path.Homotopic.trans_assoc α δ δ.symm).symm).trans
    ((e.hcomp (.refl _)).trans (.trans_symm δ))

theorem collar_fill {M L : Manifold} [ConnectedSpace M] {W : Type} [TopologicalSpace W]
    {q r : ℕ} (P : Passage M L W q r) (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (hi : IsoOnLoops P.incoming) {A : Sphere L q} {i : Fin r} {x y : L}
    (label : SameLabel P.upper A (P.belts i) x y) (α β : Path x y)
    (ha : range α ⊆ range A.incl) (hb : range β ⊆ range (P.belts i).incl)
    {c : ↥((unionOf P.belts)ᶜ)} (γ : Path c c)
    (F : (γ.map (incl (unionOf P.belts)ᶜ).continuous).toContinuousMap.Homotopy
      (α.trans β.symm).toContinuousMap) (h : ∀ t, F (t,0) = F (t,1)) :
    γ.Homotopic (.refl _) := by
  apply fill_inner P hn hq hd hi
  apply free_null (β := (α.trans β.symm).map P.upper.continuous)
    _ _ (labelled_null label α β ha hb)
  · exact ⟨⟨P.upper ∘ F,P.upper.continuous.comp F.continuous⟩,
      fun t => congrArg P.upper (F.apply_zero t),fun t => congrArg P.upper (F.apply_one t)⟩
  · exact fun t => congrArg P.upper (h t)

open Filter JetSpec MultiJet
open private zero_mem static_velocity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet

/-- Relative general position on the smooth part used to cap the lens.
Graph control can exclude belts outside the frozen collar even when
their codimension is only two. -/
theorem relative_embedding (P L : Manifold) [CompactSpace P]
    (hd : 2 * P.dim < L.dim) (f : P → L) (hf : Smooth P L f)
    (hi : range f ⊆ L.model.interior L)
    (C : Set P) (hc : IsClosed C) (bd : P.model.boundary P ⊆ C)
    (inj : InjOn f C) (imm : ∀ x ∈ C, Function.Injective (mfderiv P.model L.model f x))
    (O : Set (P × L)) (op : IsOpen O) (graph : ∀ x, (x,f x) ∈ O)
    {r : ℕ} (s : Fin r → Stratum L)
    (low : ∀ j, P.dim + (s j).domain.dim < L.dim) :
    ∃ g : P → L, Embedding P L g ∧ EqOn g f C ∧ (∀ x, (x,g x) ∈ O) ∧
      ∀ x ∉ C, ∀ j, g x ∉ range (s j).incl := by
  let Q : Fin 1 → Manifold := fun _ => P
  let F : MapsAt Q L false := fun _ z => f z.2
  let K : Fixed Q false := fun _ => Prod.snd ⁻¹' C
  have ad : Admissible F := by
    intro i
    exact ⟨(ContMDiff.comp hf (contMDiff_snd («I» := 𝓘(ℝ,Time false)))).contMDiffOn,
      fun _ _ => ⟨hf,fun x => hi (mem_range_self x)⟩⟩
  have rel : Relative K := by
    have cu : cube false = univ := Set.eq_univ_of_forall fun t =>
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    intro i
    refine ⟨hc.preimage continuous_snd,fun t _ x h => ?_⟩
    rcases h with h|h
    · exact bd h
    · simp [cu] at h
  let _ : ∀ i, CompactSpace (Q i) := fun _ => inferInstanceAs (CompactSpace P)
  obtain ⟨H,h0,sm,st,fr⟩ := perturbation 1 Q L false F K ad rel 2 r s
  let G : ℝ × P → P × L := fun z => (z.2,H z.1 0 (0,z.2))
  have cg : Continuous G := by
    refine continuous_snd.prodMk ((sm 0).continuousOn.comp_continuous
      (f := fun z : ℝ × P => (z.1,(0 : Time false),z.2)) (by fun_prop) ?_)
    exact fun z => ⟨trivial,zero_mem,trivial⟩
  let bad := Prod.fst '' (G ⁻¹' Oᶜ)
  have cl : IsClosed bad := isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage cg)
  have good : (0 : ℝ) ∈ badᶜ := by
    rintro ⟨⟨a,x⟩,hx,ha⟩
    change a = 0 at ha
    subst a
    apply hx
    change (x,H 0 0 (0,x)) ∈ O
    rw [h0]
    exact graph x
  obtain ⟨a,⟨gen,sh⟩,ga⟩ := (fr.and_eventually
    (mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds good) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ badᶜ)).exists
  have fix (i : Fin 1) (x : P) (hx : x ∈ C) : H a i (0,x) = f x :=
    (st a).2 i |>.1 (show ((0 : Time false),x) ∈ K i from hx)
  have reg (i : Fin 1) (x : Q i) (hx : (0,x) ∈ K i) :
      Function.Injective (spatial (H a) 0 i x) := by
    rw [((st a).2 i).2 0 zero_mem x hx |>.1]
    exact imm x hx
  have one : InjOn (fun p : Σ i, Q i => H a p.1 (0,p.2)) {p | (0,p.2) ∈ K p.1} := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy e
    obtain rfl := Subsingleton.elim i j
    change H a i (0,x) = H a i (0,y) at e
    rw [fix i x hx,fix i y hy] at e
    exact congrArg (Sigma.mk i) (inj hx hy e)
  have emb := (MultiJet.embedding 1 Q L (H a) K (st a).1 gen (fun _ => hd) reg one).1 0
  refine ⟨_,emb,fun x hx => fix 0 x hx,fun x => Classical.byContradiction (fun hx => ga ⟨(a,x),hx,rfl⟩),?_⟩
  rintro x hx j ⟨y,hy⟩
  apply pair_obstruction (X := P) (Y := (s j).domain) (M := L)
    (spatial (H a) 0 0 x)
    (mfderiv (s j).domain.model L.model (s j).incl y).toLinearMap (low j)
  intro w
  obtain ⟨u,v,z,hz⟩ := sh 0 0 zero_mem x hx j y hy.symm w
  rw [static_velocity] at hz
  refine ⟨v,-z,?_⟩
  rw [map_neg,sub_neg_eq_add]
  exact hz

open Whitney in
theorem remove_clean {A : Sphere L q} {B : Sphere L r} {avoid : Set L} {x y : L}
    (hq : 2 ≤ q) (hr : 3 ≤ r) (dim : L.dim = q+r)
    {D : Plane → L} {a : Sheet L (q-1)} {b : Sheet L (r-1)} {U : Set L}
    (clean : Clean D a b U) (dis : Disjoint U avoid)
    (left : D (arc 0 (-1)) = x) (right : D (arc 0 1) = y)
    (ea : U ∩ range A.incl = U ∩ a.points) (eb : U ∩ range B.incl = U ∩ b.points) :
    Removal A B avoid x y :=
  ⟨D,a,b,U,clean,dis,left,right,ea,eb,
    Whitney.cancellation (by omega) (by omega) (by omega) D a b U clean⟩


/-- Smooth and embed a continuous filling relative to a closed collar.
The source may extend past the collar, so this applies also to a disk
cut out of a smooth closed surface. The open graph condition can track
which part of the extended source must stay off the belts. -/
theorem embed_filling (P L : Manifold) [CompactSpace P]
    (dim : P.dim = 2) (hn : 5 ≤ L.dim) (hd : q+3 ≤ L.dim)
    (s : Fin r → Sphere L q) (f : P → L) (hf : Continuous f)
    (hi : range f ⊆ L.model.interior L)
    (C : Set P) (hc : IsClosed C) (bd : P.model.boundary P ⊆ C)
    (near : ∃ V, IsOpen V ∧ C ⊆ V ∧ ContMDiffOn P.model L.model ∞ f V)
    (inj : InjOn f C) (imm : ∀ x ∈ C, Function.Injective (mfderiv P.model L.model f x))
    (O : Set (P × L)) (op : IsOpen O) (graph : ∀ x, (x,f x) ∈ O) :
    ∃ g : P → L, Embedding P L g ∧ EqOn g f C ∧ (∀ x, (x,g x) ∈ O) ∧
      ∀ x ∉ C, g x ∉ unionOf s := by
  obtain ⟨V,ov,cv,dv⟩ := near
  obtain ⟨U,ou,cu,uv⟩ := normal_exists_closure_subset hc ov cv
  have oi : IsOpen (L.model.interior L) := L.model.isOpen_interior (n := ∞) (by simp)
  obtain ⟨H,h,dh⟩ := Position.smoothing P L f (closure U)
    (O ∩ Prod.snd ⁻¹' L.model.interior L) hf isClosed_closure ⟨V,ov,uv,dv⟩
    (op.inter (oi.preimage continuous_snd)) (fun x => ⟨graph x,hi (mem_range_self x)⟩)
  let F := fun x => H (1,x)
  have eq : EqOn F f (closure U) := fun x hx => h.2.2.1 1 x hx
  have fix := eq.mono (cu.trans subset_closure)
  have reg : ∀ x ∈ C, Function.Injective (mfderiv P.model L.model F x) := by
    intro x hx
    have eg : F =ᶠ[𝓝 x] f := Filter.eventually_of_mem (ou.mem_nhds (cu hx))
      fun y hy => eq (subset_closure hy)
    rw [eg.mfderiv_eq]
    exact imm x hx
  have df : InjOn F C := fun x hx y hy e => inj hx hy
    ((fix hx).symm.trans (e.trans (fix hy)))
  obtain ⟨g,emb,eg,gr,av⟩ := relative_embedding P L (by omega) F dh
    (range_subset_iff.mpr fun x => (h.2.2.2 1 x).2) C hc bd df reg O op
    (fun x => (h.2.2.2 1 x).1) (fun j => (s j).toStratum) (by
      intro j
      rw [(s j).dim]
      omega)
  refine ⟨g,emb,eg.trans fix,gr,fun x hx hit => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hit
  exact av x hx j hj


section Radial

variable {X Y W T : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace T]

theorem descend_track (u : C(T,X)) (v : C(T,Y))
    (hu : Topology.IsQuotientMap u) (hv : Topology.IsQuotientMap v)
    (ker : ∀ a b, u a = u b ↔ v a = v b)
    (j : C(X,W)) (k : C(Y,W)) (H : C(T,C(I,W)))
    (consistent : ∀ a b, u a = u b → H a = H b)
    (start : ∀ a, H a 0 = j (u a)) (finish : ∀ a, H a 1 = k (v a)) :
    ∃ e : X ≃ₜ Y, (∀ a, e (u a) = v a) ∧
      Nonempty (j.Homotopy (k.comp ⟨e,e.continuous⟩)) := by
  let f := hu.lift v (fun {a b} => (ker a b).mp)
  let g := hv.lift u (fun {a b} => (ker a b).mpr)
  have ef (a) : f (u a) = v a := DFunLike.congr_fun (hu.lift_comp v (fun {a b} => (ker a b).mp)) a
  have eg (a) : g (v a) = u a := DFunLike.congr_fun (hv.lift_comp u (fun {a b} => (ker a b).mpr)) a
  let e : X ≃ₜ Y := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      obtain ⟨a,rfl⟩ := hu.surjective x
      exact (congrArg g (ef a)).trans (eg a)
    right_inv := by
      intro y
      obtain ⟨a,rfl⟩ := hv.surjective y
      exact (congrArg f (eg a)).trans (ef a)
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }
  let G := hu.lift H (fun {a b} => consistent a b)
  have eq (a) : G (u a) = H a := DFunLike.congr_fun (hu.lift_comp H (fun {a b} => consistent a b)) a
  refine ⟨e,ef,⟨⟨⟨fun p => G p.2 p.1,by fun_prop⟩,?_,?_⟩⟩⟩
  · intro x
    obtain ⟨a,rfl⟩ := hu.surjective x
    exact (congrArg (fun h : C(I,W) => h 0) (eq a)).trans (start a)
  · intro x
    obtain ⟨a,rfl⟩ := hu.surjective x
    change G (u a) 1 = k (f (u a))
    rw [eq,ef,finish]

abbrev Radius := {r : unitInterval // 0 < r}
def rimRadius : Radius := ⟨1,zero_lt_one⟩

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- E is the common closed exterior, B the disjoint sum of products of
angular spheres. Both punctured faces are glued to E only at radius 1. -/
def seam (rim : B → E) (a b : E ⊕ B × Radius) : Prop :=
  a = b ∨ ∃ z, (a = .inl (rim z) ∧ b = .inr (z,rimRadius)) ∨
    (b = .inl (rim z) ∧ a = .inr (z,rimRadius))

theorem radial_track (rim : B → E) (u : C(E ⊕ B × Radius,X)) (v : C(E ⊕ B × Radius,Y))
    (hu : Topology.IsQuotientMap u) (hv : Topology.IsQuotientMap v)
    (su : ∀ a b, u a = u b ↔ seam rim a b) (sv : ∀ a b, v a = v b ↔ seam rim a b)
    (j : C(X,W)) (k : C(Y,W)) (ext : C(E,C(I,W))) (handle : C(B × I × I,W))
    (rim_eq : ∀ z t, ext (rim z) t = handle (z,1,1))
    (e0 : ∀ z, j (u (.inl z)) = ext z 0) (e1 : ∀ z, k (v (.inl z)) = ext z 1)
    (newFace : ∀ z r, j (u (.inr (z,r))) = handle (z,r.val,1))
    (oldFace : ∀ z r, k (v (.inr (z,r))) = handle (z,1,r.val)) :
    ∃ e : X ≃ₜ Y, (∀ a, e (u a) = v a) ∧
      Nonempty (j.Homotopy (k.comp ⟨e,e.continuous⟩)) := by
  let R : C((B × Radius) × I,W) := ⟨fun p => handle (p.1.1,
    Icc.convexComb p.1.2.val 1 p.2,Icc.convexComb 1 p.1.2.val p.2), by
      apply handle.continuous.comp
      exact (by fun_prop : Continuous fun p : (B × Radius) × I => p.1.1).prodMk
        ((Icc.continuous_convexComb_prod.comp
          (show Continuous (fun p : (B × Radius) × I => (p.1.2.val,(1 : I),p.2)) by fun_prop)).prodMk
          (Icc.continuous_convexComb_prod.comp
          (show Continuous (fun p : (B × Radius) × I => ((1 : I),p.1.2.val,p.2)) by fun_prop)))⟩
  let H : C(E ⊕ B × Radius,C(I,W)) :=
    ⟨Sum.elim ext R.curry,ext.continuous.sumElim R.curry.continuous⟩
  have edge (z : B) : H (.inl (rim z)) = H (.inr (z,rimRadius)) := by
    apply ContinuousMap.ext
    intro t
    change ext (rim z) t = handle (z,Icc.convexComb 1 1 t,Icc.convexComb 1 1 t)
    rw [rim_eq,Icc.convexComb_eq]
  apply descend_track u v hu hv (fun a b => (su a b).trans (sv a b).symm) j k H
  · intro a b h
    rcases (su a b).mp h with rfl|⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact edge z
    · exact (edge z).symm
  · rintro (z|⟨z,r⟩)
    · exact (e0 z).symm
    · change handle (z,Icc.convexComb r.val 1 0,Icc.convexComb 1 r.val 0) = _
      rw [newFace,Icc.convexComb_zero,Icc.convexComb_zero]
  · rintro (z|⟨z,r⟩)
    · exact (e1 z).symm
    · change handle (z,Icc.convexComb r.val 1 1,Icc.convexComb 1 r.val 1) = _
      rw [oldFace,Icc.convexComb_one,Icc.convexComb_one]

end Radial

section LayerProof
set_option synthInstance.maxHeartbeats 200000
open Whitney
variable {d : ℕ}

private theorem dir_norm (u : UnitDir d) : ‖u.val‖ = 1 := by
  simp

private def rayD (u : UnitDir d) (t : I) : BallD d :=
  ⟨t.val • u.val, by simpa [Metric.mem_closedBall,norm_smul,dir_norm,
    Real.norm_eq_abs,abs_of_nonneg t.property.1] using t.property.2⟩

private theorem ray_norm (u : UnitDir d) (t : I) : ‖(rayD u t).val‖ = t.val := by
  simp [rayD,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]

private theorem ray_one (u : UnitDir d) : rayD u 1 = pointD u :=
  Subtype.ext (one_smul ℝ _)

private theorem ray_onto (hd : 0 < d) (x : BallD d) :
    ∃ u t, rayD u t = x := by
  by_cases h : x.val = 0
  · let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : Block d))).mpr
      (show (0:ℝ) ≤ 1 by norm_num)
    exact ⟨⟨u,hu⟩,0,Subtype.ext ((zero_smul ℝ u).trans h.symm)⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨⟨‖x.val‖⁻¹ • x.val,?_⟩,⟨‖x.val‖,norm_nonneg _,?_⟩,
    Subtype.ext (smul_inv_smul₀ hn _)⟩
  · simp [norm_smul,hn]
  · simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

private theorem ray_unique {u v : UnitDir d} {s t : Radius}
    (e : rayD u s.val = rayD v t.val) : s = t ∧ u = v := by
  have eq : s = t := Subtype.ext (Subtype.ext (by
    rw [← ray_norm u,← ray_norm v,e]))
  subst t
  exact ⟨rfl,Subtype.ext (smul_right_injective (Block d)
    (show s.val.val ≠ 0 from ne_of_gt s.property) (congrArg Subtype.val e))⟩

variable {X E A B : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace A] [TopologicalSpace B] {rim : B → E}
  {c : B → A × UnitDir d} {S : Set X}

private def forgetR : E ⊕ B × Radius → E ⊕ B × I :=
  Sum.map id (Prod.map id Subtype.val)

private theorem puncture (f : C(E ⊕ B × I,X)) (hf : Topology.IsQuotientMap f)
    (h : ∀ z, f z ∈ Sᶜ ↔ z ∈ range (forgetR (E := E) (B := B))) :
    ∃ u : C(E ⊕ B × Radius,↥(Sᶜ)), Topology.IsQuotientMap u ∧
      ∀ z, (u z).val = f (forgetR z) := by
  have co : Continuous (forgetR (E := E) (B := B)) :=
    continuous_id.sumMap (continuous_id.prodMap continuous_subtype_val)
  have op : IsOpenMap (forgetR (E := E) (B := B)) :=
    IsOpenMap.id.sumMap (IsOpenMap.id.prodMap
      (isOpen_lt (continuous_const (y := (0:I))) continuous_id).isOpenMap_subtype_val)
  let u : C(E ⊕ B × Radius,↥(Sᶜ)) := ⟨fun z => ⟨f (forgetR z),
    (h _).mpr ⟨z,rfl⟩⟩,(f.continuous.comp co).subtype_mk _⟩
  refine ⟨u,⟨.of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_,
    fun hs => hs.preimage u.continuous⟩,?_⟩,fun z => rfl⟩
  · have eq : f ⁻¹' (Subtype.val '' s) = forgetR '' (u ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨x,hx,ex⟩
        obtain ⟨w,rfl⟩ := (h z).mp (ex ▸ x.property)
        exact ⟨w,show u w ∈ s from (show x = u w from Subtype.ext ex) ▸ hx,rfl⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨u w,hw,rfl⟩
    have ho : IsOpen (Subtype.val '' s : Set X) :=
      hf.isCoinducing.isOpen_preimage.mp (eq.symm ▸ op _ hs)
    simpa [Set.preimage_image_eq _ Subtype.val_injective] using ho.preimage
      (continuous_subtype_val (p := fun x => x ∈ Sᶜ))
  · intro x
    obtain ⟨z,hz⟩ := hf.surjective x.val
    obtain ⟨w,rfl⟩ := (h z).mp (hz.symm ▸ x.property)
    exact ⟨w,Subtype.ext hz⟩

private theorem face_quotient [CompactSpace E] [CompactSpace B] [T2Space X]
    (D : FaceData X E A B d rim c S) (hd : 0 < d)
    (hc : Continuous c) (bc : Function.Bijective c) :
    ∃ u : C(E ⊕ B × Radius,↥(Sᶜ)), Topology.IsQuotientMap u ∧
      (∀ a b, u a = u b ↔ seam rim a b) ∧
      (∀ e, (u (.inl e)).val = D.keep e) ∧
      ∀ b t, (u (.inr (b,t))).val = D.face ((c b).1,rayD (c b).2 t.val) := by
  let g := fun p : B × I => ((c p.1).1,rayD (c p.1).2 p.2)
  have cg : Continuous g := by unfold g rayD; fun_prop
  let f : C(E ⊕ B × I,X) := ⟨Sum.elim D.keep (D.face ∘ g),
    D.keep.continuous.sumElim (D.face.continuous.comp cg)⟩
  have onto : Function.Surjective f := by
    intro x
    rcases D.cover x with ⟨e,rfl⟩|⟨⟨a,v⟩,rfl⟩
    · exact ⟨.inl e,rfl⟩
    obtain ⟨u,t,rfl⟩ := ray_onto hd v
    obtain ⟨b,hb⟩ := bc.2 (a,u)
    refine ⟨.inr (b,t),?_⟩
    change D.face ((c b).1,rayD (c b).2 t) = _
    rw [hb]
  have good : ∀ z, f z ∈ Sᶜ ↔ z ∈ range (forgetR (E := E) (B := B)) := by
    rw [D.center]
    rintro (e|⟨b,t⟩)
    · refine iff_of_true ?_ ⟨.inl e,rfl⟩
      rintro ⟨a,ha⟩
      obtain ⟨w,_,hw⟩ := (D.meet e _).mp ha.symm
      have h := congrArg (fun p : A × BallD d => ‖p.2.val‖) hw
      change ‖(0 : Block d)‖ = ‖(c w).2.val‖ at h
      simp at h
    · constructor
      · intro h
        have ht : 0 < t := by
          by_contra! he
          have et := le_antisymm he (show (0:I) ≤ t from t.property.1)
          subst t
          apply h
          refine ⟨(c b).1,congrArg D.face (Prod.ext rfl (Subtype.ext ?_))⟩
          exact (zero_smul ℝ _).symm
        exact ⟨.inr (b,⟨t,ht⟩),rfl⟩
      · rintro ⟨e|⟨w,s⟩,hw⟩
        · cases hw
        change Sum.inr (α := E) (w,s.val) = Sum.inr (b,t) at hw
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj hw)
        rintro ⟨a,ha⟩
        have eq := congrArg (fun p : A × BallD d => ‖p.2.val‖) (D.embedded ha)
        change ‖(0 : Block d)‖ = ‖(rayD (c w).2 s.val).val‖ at eq
        rw [norm_zero,ray_norm] at eq
        exact (ne_of_gt s.property) (Subtype.ext eq.symm)
  obtain ⟨u,hu,eu⟩ := puncture f
    (f.continuous.isClosedMap.isQuotientMap f.continuous onto) good
  have left (e) : (u (.inl e)).val = D.keep e := eu _
  have right (b t) : (u (.inr (b,t))).val = D.face ((c b).1,rayD (c b).2 t.val) := eu _
  have link (e b t) : u (.inl e) = u (.inr (b,t)) ↔ e = rim b ∧ t = rimRadius := by
    rw [Subtype.ext_iff,left,right,D.meet]
    constructor
    · rintro ⟨w,rfl,hw⟩
      obtain ⟨ha,hv⟩ := Prod.mk.inj hw
      rw [← ray_one] at hv
      obtain ⟨ht,hd'⟩ := ray_unique (t := rimRadius) hv
      exact ⟨congrArg rim (bc.1 (Prod.ext ha hd')).symm,ht⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨b,rfl,Prod.ext rfl (ray_one _)⟩
  refine ⟨u,hu,?_,left,right⟩
  intro a b
  constructor
  · cases a with
    | inl e =>
      cases b with
      | inl e' =>
        intro h
        rw [Subtype.ext_iff,left,left] at h
        exact Or.inl (congrArg Sum.inl (D.inj h))
      | inr p =>
        obtain ⟨w,t⟩ := p
        intro h
        obtain ⟨rfl,rfl⟩ := (link e w t).mp h
        exact Or.inr ⟨w,Or.inl ⟨rfl,rfl⟩⟩
    | inr p =>
      obtain ⟨w,t⟩ := p
      cases b with
      | inl e =>
        intro h
        obtain ⟨rfl,rfl⟩ := (link e w t).mp h.symm
        exact Or.inr ⟨w,Or.inr ⟨rfl,rfl⟩⟩
      | inr p =>
        obtain ⟨w',t'⟩ := p
        intro h
        rw [Subtype.ext_iff,right,right] at h
        obtain ⟨ha,hv⟩ := Prod.mk.inj (D.embedded h)
        obtain ⟨ht,hd'⟩ := ray_unique hv
        have hw := bc.1 (Prod.ext ha hd')
        subst w' t'
        exact Or.inl rfl
  · rintro (rfl|⟨w,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
    · rfl
    · exact (link _ _ _).mpr ⟨rfl,rfl⟩
    · exact ((link _ _ _).mpr ⟨rfl,rfl⟩).symm

theorem prove_layerPassage : layerPassage := by
  intro M L W E _ _ _ q r h D hq hd
  have dim := D.dim
  obtain ⟨u,hu,su,lu,ru⟩ := face_quotient D.higher (by omega) (by fun_prop)
    ⟨by rintro ⟨i,a,b⟩ ⟨j,c,d⟩; simp; tauto,by rintro ⟨⟨i,b⟩,a⟩; exact ⟨(i,a,b),rfl⟩⟩
  obtain ⟨v,hv,sv,lv,rv⟩ := face_quotient D.lower (by omega) (by fun_prop)
    ⟨by rintro ⟨i,a,b⟩ ⟨j,c,d⟩; simp; tauto,by rintro ⟨⟨i,a⟩,b⟩; exact ⟨(i,a,b),rfl⟩⟩
  let outside : C(E,C(I,W)) := (show C(E × I,W) from
    ⟨fun p => D.top (D.lower.keep p.1),by fun_prop⟩).curry
  let inside : C(Angles r q h × I × I,W) := ⟨fun p =>
    D.block (p.1.1,rayD p.1.2.1 p.2.1,rayD p.1.2.2 p.2.2),by unfold rayD; fun_prop⟩
  have edge (z : Angles r q h) (t : I) : outside (D.rim z) t = inside (z,1,1) := by
    change D.top (D.lower.keep (D.rim z)) =
      D.block (z.1,rayD z.2.1 1,rayD z.2.2 1)
    rw [ray_one,ray_one, (D.lower.meet _ ((z.1,z.2.1),pointD z.2.2)).mpr
      ⟨z,rfl,rfl⟩,D.attach]
  obtain ⟨e,_,⟨track⟩⟩ := radial_track D.rim u v hu hv su sv
    (D.cut.comp (incl (unionOf D.belts)ᶜ)) (D.top.comp (incl (unionOf D.old)ᶜ))
    outside inside edge
    (fun z => (congrArg D.cut (lu z)).trans (D.unchanged z))
    (fun z => congrArg D.top (lv z))
    (by
      intro z t
      change D.cut (u _).val = D.block (z.1,rayD z.2.1 t.val,rayD z.2.2 1)
      rw [ru,ray_one]; exact D.free _ _ _)
    (by
      intro z t
      change D.top (v _).val = D.block (z.1,rayD z.2.1 1,rayD z.2.2 t.val)
      rw [rv,ray_one]; exact D.attach _ _ _)
  let back := (incl (unionOf D.old)ᶜ).comp (⟨e,e.continuous⟩ : C(↥((unionOf D.belts)ᶜ),_))
  exact ⟨⟨D.level,D.old,D.belts,D.apart,D.incoming,D.upper,e,
    ((D.strip.compContinuousMap (incl (unionOf D.belts)ᶜ)).trans track).trans
      (D.cylinder.compContinuousMap back)⟩,rfl,rfl,rfl,rfl⟩

end LayerProof
open Whitney

theorem sphere_closed (A : Sphere L q) : IsClosed (range A.incl) := by
  obtain ⟨e⟩ := A.sphere
  let := e.symm.compactSpace
  exact (isCompact_range A.embedded.1.1.continuous).isClosed

/-- The open strip in the sphere covers its entire contact with the disk.
The compact remainder of the sphere can be removed from the ambient chart. -/
structure Contact (A : Sphere L q) (a : Sheet L (q-1)) (D : Plane → L)
    (g : ℝ → ℝ) : Prop where
  sub : a.points ⊆ range A.incl
  remote : IsClosed (range A.incl \ a.points)
  meet : D '' lens ∩ range A.incl = (D ∘ arc g) '' Icc (-1) 1
  trace : ∀ t ∈ Icc (-1:ℝ) 1, D (arc g t) = a.f (t,0) ∧
    ∀ (v : Plane) (w : Block (q-1)),
      HEq (mfderivWithin 𝓘(ℝ,Plane) L.model D lens (arc g t) v)
        (mfderiv 𝓘(ℝ,Strip (q-1)) L.model a.f (t,0) (0,w)) → w = 0

variable {A : Sphere L q} {B : Sphere L r} {a : Sheet L (q-1)}
  {b : Sheet L (r-1)} {D : Plane → L} {g : ℝ → ℝ}

theorem Contact.covers (h : Contact A a D g) : D '' lens ∩ range A.incl ⊆ a.points := by
  rw [h.meet]
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,a.contains t ht,(h.trace t ht).1.symm⟩

theorem Contact.edge (h : Contact A a D g) : Edge D a g := by
  refine ⟨⟨?_,h.trace⟩,fun x hx => h.covers ⟨hx.1,closure_minimal h.sub (sphere_closed A) hx.2⟩⟩
  rw [← h.meet]
  exact Subset.antisymm (inter_subset_inter_right _ h.sub)
    (fun _ hx => ⟨hx.1,h.covers hx⟩)

theorem Contact.localize (h : Contact A a D g) {U : Set L}
    (hu : U ⊆ (range A.incl \ a.points)ᶜ) : U ∩ range A.incl = U ∩ a.points :=
  Subset.antisymm (fun _ hx => ⟨hx.1,Classical.byContradiction fun e => hu hx.1 ⟨hx.2,e⟩⟩)
    (fun _ hx => ⟨hx.1,h.sub hx.2⟩)

theorem isolate_disk (hq : 2 ≤ q) (hr : 3 ≤ r) (dim : L.dim = q+r)
    (disk : Patch L D lens) (inside : D '' lens ⊆ L.model.interior L)
    (ha : Contact A a D 0) (hb : Contact B b D height) (opp : Opposite a b)
    (fin : (range A.incl ∩ range B.incl).Finite)
    {avoid : Set L} (cl : IsClosed avoid) (dis : Disjoint (D '' lens) avoid) :
    Removal A B avoid (D (arc 0 (-1))) (D (arc 0 1)) := by
  let hits := (D ∘ arc 0) '' ({-1,1} : Set ℝ)
  let extra := (range A.incl ∩ range B.incl) \ hits
  let U := (((L.model.interior L ∩ avoidᶜ) ∩ extraᶜ) ∩
    (range A.incl \ a.points)ᶜ) ∩ (range B.incl \ b.points)ᶜ
  have oi : IsOpen (L.model.interior L) := L.model.isOpen_interior (n := ∞) (by simp)
  have oe : IsOpen extraᶜ := (fin.subset sdiff_subset).isClosed.isOpen_compl
  have ou : IsOpen U := (((oi.inter cl.isOpen_compl).inter oe).inter
    ha.remote.isOpen_compl).inter hb.remote.isOpen_compl
  have du : D '' lens ⊆ U := by
    intro z hz
    refine ⟨⟨⟨⟨inside hz,disjoint_left.mp dis hz⟩,?_⟩,
      fun h => h.2 (ha.covers ⟨hz,h.1⟩)⟩,fun h => h.2 (hb.covers ⟨hz,h.1⟩)⟩
    rintro ⟨⟨za,zb⟩,no⟩
    obtain ⟨t,ht,et⟩ := ha.meet ▸ (show z ∈ D '' lens ∩ range A.incl from ⟨hz,za⟩)
    obtain ⟨s,hs,es⟩ := hb.meet ▸ (show z ∈ D '' lens ∩ range B.incl from ⟨hz,zb⟩)
    have eq : arc 0 t = arc height s := congrArg Subtype.val
      (disk.2.1.injective (a₁ := ⟨_,(in_lens _ ht).1⟩) (a₂ := ⟨_,(in_lens _ hs).2⟩)
        (et.trans es.symm))
    have ts : t = s := congrArg Prod.fst eq
    subst s
    have e : (0 : ℝ) = t^2-1 := congrArg Prod.snd eq
    apply no
    refine ⟨t,?_,et⟩
    change t = -1 ∨ t = 1
    exact or_iff_not_imp_left.mpr fun hn => by
      have h := mul_eq_zero.mp (show (t+1)*(t-1) = 0 by nlinarith)
      rcases h with h|h
      · exact False.elim (hn (by linarith))
      · linarith
  have ea := ha.localize (U := U) (fun _ h => h.1.2)
  have eb := hb.localize (U := U) (fun _ h => h.2)
  refine remove_clean hq hr dim (D := D) (a := a) (b := b) (U := U)
    ⟨disk,ha.edge,hb.edge,opp,ou,du,fun _ h => h.1.1.1.1,?_⟩
    (disjoint_left.mpr fun _ h => h.1.1.1.2) rfl rfl ea eb
  apply Subset.antisymm
  · rintro z ⟨⟨hu,za⟩,zb⟩
    exact Classical.byContradiction fun hn => hu.1.1.2 ⟨⟨ha.sub za,hb.sub zb⟩,hn⟩
  · rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc (-1:ℝ) 1 := by
      rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num
    have he : arc 0 t = arc height t := by
      rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num [arc,height]
    refine ⟨⟨du (mem_image_of_mem D (in_lens _ ht').1),
      ⟨_,a.contains t ht',(ha.trace t ht').1.symm⟩⟩,?_⟩
    exact ⟨_,b.contains t ht',(hb.trace t ht').1.symm.trans (congrArg D he.symm)⟩

end IndexGeometry.TOP08.Belt
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}

theorem Sphere.interior (A : Sphere L q) (x : A.domain) :
    x ∈ A.domain.model.interior A.domain :=
  (A.domain.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (show x ∉ A.domain.model.boundary A.domain by rw [A.closedFace]; simp)

abbrev coord (A : Sphere L q) (x : A.domain) :=
  extChartAt A.domain.model x

abbrev reprAt (A : Sphere L q) (x : A.domain) :=
  extChartAt L.model (A.incl x) ∘ A.incl ∘ (coord A x).symm

theorem coord_deriv (A : Sphere L q) (x : A.domain) :
    ContDiffAt ℝ ∞ (reprAt A x) (coord A x x) ∧
    HasFDerivAt (reprAt A x)
      (mfderiv A.domain.model L.model A.incl x : Ambient A.domain →L[ℝ] Ambient L)
      (coord A x x) := by
  have hn := mem_interior_iff_mem_nhds.mp (show coord A x x ∈ interior (range A.domain.model)
    from A.interior x)
  have h := A.embedded.1.1 x
  exact ⟨(contMDiffAt_iff.mp h).2.contDiffAt hn,
    (h.mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt hn⟩

theorem isolated_pair (dim : L.dim = q+r)
    (tr : ∀ x, transverse A.domain L A.incl B.toStratum x)
    (x : A.domain) (y : B.domain) (h : A.incl x = B.incl y) :
    ∀ᶠ z : A.domain × B.domain in 𝓝 (x,y), A.incl z.1 = B.incl z.2 → z = (x,y) := by
  let e := coord A x
  let d := coord B y
  let p := (e x,d y)
  let F := fun z : Ambient A.domain × Ambient B.domain => reprAt A x z.1 - reprAt B y z.2
  obtain ⟨ha,da⟩ := coord_deriv A x
  obtain ⟨hb,db⟩ := coord_deriv B y
  have df := (da.comp (f := Prod.fst) p hasFDerivAt_fst).sub (db.comp (f := Prod.snd) p hasFDerivAt_snd)
  let D : Ambient A.domain × Ambient B.domain →L[ℝ] Ambient L :=
    (mfderiv A.domain.model L.model A.incl x : Ambient A.domain →L[ℝ] Ambient L).comp
      (ContinuousLinearMap.fst ℝ _ _) -
    (mfderiv B.domain.model L.model B.incl y : Ambient B.domain →L[ℝ] Ambient L).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have sur : Function.Surjective D.toLinearMap := by
    intro v
    have hv := tr x y h
    obtain ⟨a,⟨u,rfl⟩,b,⟨w,rfl⟩,hw⟩ := Submodule.mem_sup.mp
      (show v ∈ _ from hv.symm ▸ (show v ∈ (⊤ : Submodule ℝ (Ambient L)) from trivial))
    refine ⟨(u,-w),?_⟩
    let U : Ambient A.domain →L[ℝ] Ambient L := mfderiv A.domain.model L.model A.incl x
    let V : Ambient B.domain →L[ℝ] Ambient L := mfderiv B.domain.model L.model B.incl y
    change U u - V (-w) = v
    rw [map_neg,sub_neg_eq_add]
    exact hw
  have eq : Module.finrank ℝ (Ambient A.domain × Ambient B.domain) =
      Module.finrank ℝ (Ambient L) := by
    simp [Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod,A.dim,B.dim,dim]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur,sur⟩).toContinuousLinearEquiv
  have di : HasFDerivAt F (i : _ →L[ℝ] _) p := df
  have cf : ContDiffAt ℝ ∞ F p :=
    (ha.comp (f := Prod.fst) p contDiffAt_fst).sub (hb.comp (f := Prod.snd) p contDiffAt_snd)
  let φ := cf.toOpenPartialHomeomorph F di (by simp)
  have hp : p ∈ φ.source := cf.mem_toOpenPartialHomeomorph_source di (by simp)
  have c : ContinuousAt (fun z : A.domain × B.domain => (e z.1,d z.2)) (x,y) :=
    ((continuousAt_extChartAt (I := A.domain.model) x).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((continuousAt_extChartAt (I := B.domain.model) y).comp (f := Prod.snd) continuousAt_snd)
  have zero (u : A.domain) (v : B.domain) (hu : u ∈ e.source) (hv : v ∈ d.source)
      (hit : A.incl u = B.incl v) : F (e u,d v) = 0 := by
    change extChartAt L.model (A.incl x) (A.incl (e.symm (e u))) -
      extChartAt L.model (B.incl y) (B.incl (d.symm (d v))) = 0
    rw [e.left_inv hu,d.left_inv hv,h,hit,sub_self]
  have hx : x ∈ e.source := mem_extChartAt_source _
  have hy : y ∈ d.source := mem_extChartAt_source _
  filter_upwards [c (φ.open_source.mem_nhds hp),
    prod_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hx)
      ((isOpen_extChartAt_source _).mem_nhds hy)] with z hz hz'
  intro hit
  have he := φ.injOn hz hp ((zero _ _ hz'.1 hz'.2 hit).trans (zero x y hx hy h).symm)
  exact Prod.ext (e.injOn hz'.1 hx (congrArg Prod.fst he))
    (d.injOn hz'.2 hy (congrArg Prod.snd he))

theorem finite_crossings (dim : L.dim = q+r)
    (tr : ∀ x, transverse A.domain L A.incl B.toStratum x) :
    (range A.incl ∩ range B.incl).Finite := by
  obtain ⟨ea⟩ := A.sphere
  obtain ⟨eb⟩ := B.sphere
  let := ea.symm.compactSpace
  let := eb.symm.compactSpace
  let S := {z : A.domain × B.domain | A.incl z.1 = B.incl z.2}
  have cl : IsClosed S := isClosed_eq (A.embedded.2.continuous.comp continuous_fst)
    (B.embedded.2.continuous.comp continuous_snd)
  have ds : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨U,sub,o,hU⟩ := mem_nhds_iff.mp (isolated_pair dim tr x y h)
    exact ⟨U,o,Subset.antisymm (fun _ hz => sub hz.1 hz.2)
      (singleton_subset_iff.mpr ⟨hU,h⟩)⟩
  have fs : S.Finite := cl.isCompact.finite ds
  apply (fs.image (fun z => A.incl z.1)).subset
  rintro z ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
  exact ⟨(x,y),hy.symm,rfl⟩

theorem Sphere.connected (A : Sphere L q) (hq : 2 ≤ q) : ConnectedSpace A.domain := by
  obtain ⟨e⟩ := A.sphere
  have hr : 1 < Module.rank ℝ (Block (q+1)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Block]; omega)
  let := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : Block (q+1)) (r := 1) zero_le_one)
  exact e.symm.surjective.connectedSpace e.symm.continuous

theorem Sphere.move (A : Sphere L q) (hq : 2 ≤ q) {Z : Set A.domain} (hz : Z.Finite)
    {x y : A.domain} (hx : x ∉ Z) (hy : y ∉ Z) :
    ∃ d : Diffeomorph A.domain.model A.domain.model A.domain A.domain ∞,
      d x = y ∧ ∀ z ∈ Z, d z = z := by
  let := A.connected hq
  have hb : JointTopology.IsBoundaryless A.domain.presentation :=
    (IndexGeometry.TOP08.Atlas.boundary A.domain).symm.trans A.closedFace
  obtain ⟨f,⟨hf,g,hg,l,r⟩,eq,K,_,sub,fix⟩ :=
    JointTopology.MovePoints.finiteMotion A.domain.presentation hb (A.dim.symm ▸ hq) Z hz x hx y hy
  exact ⟨⟨⟨f,g,l,r⟩,(GEO12.Support.AtlasComparison.maps _ _ _).mpr hf,
    (GEO12.Support.AtlasComparison.maps _ _ _).mpr hg⟩,
    eq,fun z h => fix z (fun hk => sub hk h)⟩

abbrev StripChart (A : Sphere L q) :=
  PartialDiffeomorph 𝓘(ℝ,Strip (q-1)) A.domain.model (Strip (q-1)) A.domain ∞

private def affineChart {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (R : V ≃L[ℝ] W) (x : V) (y : W)
    (δ : ℝ) (hδ : δ ≠ 0) : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,W) V W ∞ where
  toFun v := y + R (δ • (v-x))
  invFun w := x + δ⁻¹ • R.symm (w-y)
  left_inv v := by simp [inv_smul_smul₀ hδ]
  right_inv w := by simp [smul_inv_smul₀ hδ]
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (show ContDiff ℝ ∞ (fun v => y + R (δ • (v-x))) by fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (show ContDiff ℝ ∞ (fun w => x + δ⁻¹ • R.symm (w-y)) by fun_prop)

theorem Sphere.strip (A : Sphere L q) (hq : 2 ≤ q) {Z : Set A.domain} (hz : Z.Finite)
    {x y : A.domain} (hx : x ∉ Z) (hy : y ∉ Z) (ne : x ≠ y) :
    ∃ φ : StripChart A, (∀ t ∈ Icc (-1 : ℝ) 1, (t,0) ∈ φ.source) ∧
      φ (-1,0) = x ∧ φ (1,0) = y ∧ Disjoint φ.target Z := by
  obtain ⟨e,ex,_⟩ := ambient_chart (A.interior x)
  let V := e.source ∩ Zᶜ
  have ov : IsOpen V := e.open_source.inter hz.isClosed.isOpen_compl
  let R : Strip (q-1) ≃L[ℝ] Ambient A.domain := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Strip,Block,Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod,A.dim]; omega)
  let ψ := e.toOpenPartialHomeomorph.restrOpen V ov
  have hxψ : x ∈ ψ.source := ⟨ex,ex,hx⟩
  have hT := ψ.open_target.mem_nhds (ψ.map_source hxψ)
  have hR : ContinuousAt (fun z => ψ x + R z) 0 := by fun_prop
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp
    (hR (by simpa using hT : ψ.target ∈ 𝓝 (ψ x + R 0)))
  let δ := ε/3
  let a := affineChart R (-1,0) (ψ x) δ (by unfold δ; positivity)
  let b : PartialDiffeomorph A.domain.model 𝓘(ℝ,Ambient A.domain)
      A.domain (Ambient A.domain) ∞ :=
    ⟨ψ.toPartialEquiv,ψ.open_source,ψ.open_target,
      e.contMDiffOn_toFun.mono (fun _ h => h.1),
      e.contMDiffOn_invFun.mono (fun _ h => h.1)⟩
  let c := a.toPartialDiffeomorph.trans b.symm
  have cin (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (t,0) ∈ c.source := by
    refine ⟨trivial,?_⟩
    apply hε
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (show 0 < δ by unfold δ; positivity)]
    have hnorm : ‖((t,0) : Strip (q-1)) - (-1,0)‖ ≤ 2 := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by norm_num)
    unfold δ
    nlinarith
  have cx : c (-1,0) = x := by
    change ψ.symm (ψ x + R (δ • (((-1,0) : Strip (q-1)) - (-1,0)))) = x
    rw [sub_self,smul_zero,map_zero,add_zero,ψ.left_inv hxψ]
  have cy : c (1,0) ∉ insert x Z := by
    rintro (h|h)
    · have w := c.toOpenPartialHomeomorph.injOn (cin 1 (by norm_num))
        (cin (-1) (by norm_num)) (h.trans cx.symm)
      norm_num at w
    · exact (c.toPartialEquiv.map_source (cin 1 (by norm_num))).1.2.2 h
  obtain ⟨d,dy,fix⟩ := A.move (y := y) hq (hz.insert x) cy (by simp [ne.symm,hy])
  refine ⟨c.trans d.toPartialDiffeomorph,fun t h => ⟨cin t h,trivial⟩,?_,dy,?_⟩
  · change d (c (-1,0)) = x
    rw [cx,fix _ (mem_insert _ _)]
  · apply disjoint_left.mpr
    intro z ht hz'
    have h : d.symm z ∈ c.target := ht.2
    rw [show d.symm z = z from d.toEquiv.injective (show d (d.symm z) = d z by rw [d.apply_symm_apply,fix z (.inr hz')])] at h
    exact h.1.2.2 hz'

def chartSheet (A : Sphere L q) (φ : StripChart A)
    (line : ∀ t ∈ Icc (-1 : ℝ) 1, (t,0) ∈ φ.source) : Sheet L (q-1) where
  U := φ.source
  opened := φ.open_source
  contains := line
  f := A.incl ∘ φ
  embedded := by
    refine ⟨ContMDiff.comp_contMDiffOn A.embedded.1.1 φ.contMDiffOn_toFun,
      A.embedded.2.comp φ.toOpenPartialHomeomorph.isEmbedding_restrict,?_⟩
    intro x hx
    rw [mfderivWithin_of_mem_nhds (φ.open_source.mem_nhds hx),mfderiv_comp x
      ((A.embedded.1.1 _).mdifferentiableAt (by simp)) (φ.mdifferentiableAt (by simp) hx)]
    exact (A.embedded.1.2 _).comp
      ((φ.isLocalDiffeomorphAt _ _ _ hx).mfderivToContinuousLinearEquiv (by simp)).injective

theorem chartSheet_points (A : Sphere L q) (φ : StripChart A) (line) :
    (chartSheet A φ line).points = A.incl '' φ.target := by
  change (A.incl ∘ φ) '' φ.source = _
  rw [image_comp]
  exact congrArg (fun s => A.incl '' s) φ.toOpenPartialHomeomorph.image_source_eq_target

theorem chartSheet_remote (A : Sphere L q) (φ : StripChart A) (line) :
    IsClosed (range A.incl \ (chartSheet A φ line).points) := by
  obtain ⟨e⟩ := A.sphere
  let := e.symm.compactSpace
  rw [chartSheet_points,← Set.image_compl_eq_range_sdiff_image A.embedded.2.injective]
  exact A.embedded.2.continuous.isClosedMap _ φ.open_target.isClosed_compl

structure Branch (A : Sphere L q) (x y : L) (bad : Set L) where
  φ : StripChart A
  line : ∀ t ∈ Icc (-1 : ℝ) 1, (t,0) ∈ φ.source
  left : A.incl (φ (-1,0)) = x
  right : A.incl (φ (1,0)) = y
  avoids : Disjoint (chartSheet A φ line).points bad

theorem branch_exists (A : Sphere L q) (hq : 2 ≤ q) {x y : L}
    (hx : x ∈ range A.incl) (hy : y ∈ range A.incl) (ne : x ≠ y)
    {bad : Set L} (fin : bad.Finite) (xn : x ∉ bad) (yn : y ∉ bad) :
    Nonempty (Branch A x y bad) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨φ,line,h,k,dis⟩ := A.strip hq (fin.preimage A.embedded.2.injective.injOn)
    (show u ∉ A.incl ⁻¹' bad from xn) (show v ∉ A.incl ⁻¹' bad from yn)
    (fun e => ne (congrArg A.incl e))
  refine ⟨⟨φ,line,congrArg A.incl h,congrArg A.incl k,?_⟩⟩
  rw [chartSheet_points]
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hbad
  exact disjoint_left.mp dis hz hbad
end IndexGeometry.TOP08.Belt
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

abbrev Branch.sheet (u : Branch A x y bad) := chartSheet A u.φ u.line

theorem Branch.sub (u : Branch A x y bad) : u.sheet.points ⊆ range A.incl := by
  rw [Branch.sheet,chartSheet_points]
  exact image_subset_range _ _

def segment (s : unitInterval) : ℝ := 2 * s.val - 1

theorem segment_mem (s : unitInterval) : segment s ∈ Icc (-1 : ℝ) 1 := by
  unfold segment
  constructor <;> linarith [s.property.1,s.property.2]

def Branch.path (u : Branch A x y bad) : Path x y where
  toFun t := u.sheet.f (segment t,0)
  continuous_toFun := u.sheet.embedded.1.continuousOn.comp_continuous
    (by unfold segment; fun_prop) (fun t => u.line _ (segment_mem t))
  source' := by rw [show segment 0 = -1 by simp [segment]]; exact u.left
  target' := by rw [show segment 1 = 1 by norm_num [segment]]; exact u.right

theorem Branch.range_path (u : Branch A x y bad) : range u.path ⊆ u.sheet.points := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,u.line _ (segment_mem t),rfl⟩

theorem Branch.simple (u : Branch A x y bad) : Function.Injective u.path := by
  intro s t e
  have h : (segment s,(0 : Block (q-1))) = (segment t,0) :=
    congrArg Subtype.val (u.sheet.embedded.2.1.injective
      (a₁ := ⟨_,u.line _ (segment_mem s)⟩) (a₂ := ⟨_,u.line _ (segment_mem t)⟩) e)
  have h' : segment s = segment t := congrArg Prod.fst h
  unfold segment at h'
  exact Subtype.ext (by linarith)

def extras (A : Sphere L q) (B : Sphere L r) (x y : L) (avoid : Set L) :=
  ((range A.incl ∩ range B.incl) \ {x,y}) ∪ avoid

structure PairStrips (A : Sphere L q) (B : Sphere L r) (x y : L) (avoid : Set L) where
  first : Branch A x y (extras A B x y avoid)
  second : Branch B x y (extras A B x y avoid)

theorem pair_strips (hq : 2 ≤ q) (hr : 2 ≤ r) (ne : x ≠ y)
    (hx : x ∈ range A.incl ∩ range B.incl) (hy : y ∈ range A.incl ∩ range B.incl)
    (fin : (range A.incl ∩ range B.incl).Finite)
    (fa : (range A.incl ∩ bad).Finite) (fb : (range B.incl ∩ bad).Finite)
    (nx : x ∉ bad) (ny : y ∉ bad) : Nonempty (PairStrips A B x y bad) := by
  let Z := extras A B x y bad
  have localize {n} (C : Sphere L n) (hc : (range C.incl ∩ bad).Finite)
      (hn : 2 ≤ n) (cx : x ∈ range C.incl) (cy : y ∈ range C.incl) :
      Nonempty (Branch C x y Z) := by
    have hz : (range C.incl ∩ Z).Finite :=
      (fin.union hc).subset fun z h =>
        h.2.elim (fun u => .inl u.1) (fun u => .inr ⟨h.1,u⟩)
    obtain ⟨b⟩ := branch_exists C hn cx cy ne hz
      (fun h => h.2.elim (fun e => e.2 (.inl rfl)) nx)
      (fun h => h.2.elim (fun e => e.2 (.inr rfl)) ny)
    refine ⟨⟨b.φ,b.line,b.left,b.right,?_⟩⟩
    exact disjoint_left.mpr fun _ h k => disjoint_left.mp b.avoids h ⟨b.sub h,k⟩
  exact ⟨⟨(localize A fa hq hx.1 hy.1).some,(localize B fb hr hx.2 hy.2).some⟩⟩

theorem PairStrips.inter (p : PairStrips A B x y bad) :
    p.first.sheet.points ∩ p.second.sheet.points = {x,y} := by
  apply Subset.antisymm
  · intro z h
    exact Classical.byContradiction fun e => disjoint_left.mp p.first.avoids h.1
      (.inl ⟨⟨p.first.sub h.1,p.second.sub h.2⟩,e⟩)
  · rintro z (rfl|e)
    · exact ⟨⟨_,p.first.line (-1) (by norm_num),p.first.left⟩,
        ⟨_,p.second.line (-1) (by norm_num),p.second.left⟩⟩
    · rw [mem_singleton_iff.mp e]
      exact ⟨⟨_,p.first.line 1 (by norm_num),p.first.right⟩,
        ⟨_,p.second.line 1 (by norm_num),p.second.right⟩⟩

variable {M : Manifold} {W : Type} [TopologicalSpace W] {k : ℕ}

def forbidden (P : Passage M L W q r) (i : Fin r) (others : Fin k → Sphere L q) :=
  unionOf others ∪ ⋃ j, ⋃ (_ : j ≠ i), range (P.belts j).incl

theorem forbidden_closed (P : Passage M L W q r) (i : Fin r) (others : Fin k → Sphere L q) :
    IsClosed (forbidden P i others) :=
  (union_closed others).union (isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => sphere_closed (P.belts j))

theorem Crossing.mem {o : Orientation L} {s : ℝ} (h : Crossing o A B x s) :
    x ∈ range A.incl ∩ range B.incl := by
  obtain ⟨u,v,_,_,_,_,hu,hv,_⟩ := h
  exact ⟨⟨_,hu⟩,⟨_,hv⟩⟩

theorem select_strips (P : Passage M L W q r) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (others : Fin k → Sphere L q) (dis : Disjoint (range A.incl) (unionOf others))
    (ot : ∀ j i x, transverse (others j).domain L (others j).incl (P.belts i).toStratum x)
    (tr : ∀ i x, transverse A.domain L A.incl (P.belts i).toStratum x)
    (i : Fin r) (ne : x ≠ y) {o : Orientation L} {s : ℝ}
    (hx : Crossing o A (P.belts i) x s) (hy : Crossing o A (P.belts i) y (-s)) :
    Nonempty (PairStrips A (P.belts i) x y (forbidden P i others)) := by
  have dim : L.dim = q+(L.dim-q) := by omega
  have fin (j) := finite_crossings (A := A) (B := P.belts j) dim (tr j)
  have apart (z : L) (h : z ∈ range (P.belts i).incl) :
      z ∉ ⋃ j, ⋃ (_ : j ≠ i), range (P.belts j).incl := by
    intro e
    obtain ⟨j,hj⟩ := mem_iUnion.mp e
    obtain ⟨n,hz⟩ := mem_iUnion.mp hj
    exact disjoint_left.mp (P.apart n) hz h
  have out (z : L) (h : z ∈ range A.incl ∩ range (P.belts i).incl) :
      z ∉ forbidden P i others :=
    fun e => e.elim (disjoint_left.mp dis h.1) (apart z h.2)
  refine pair_strips hq (by omega) ne hx.mem hy.mem (fin i) ?_ ?_ (out _ hx.mem) (out _ hy.mem)
  · apply (Set.finite_iUnion fin).subset
    rintro z ⟨hz,h|h⟩
    · exact False.elim (disjoint_left.mp dis hz h)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨_,hj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j,hz,hj⟩
  · apply (Set.finite_iUnion (fun j => finite_crossings
      (A := others j) (B := P.belts i) dim (ot j i))).subset
    rintro z ⟨hz,h|h⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j,hj,hz⟩
    · exact False.elim (apart z hz h)
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

abbrev LocalCoord (L : Manifold) :=
  PartialDiffeomorph L.model 𝓘(ℝ,Ambient L) L (Ambient L) ∞

def diffAt (f : L → Ambient L) (p : L) : Ambient L →L[ℝ] Ambient L :=
  mfderiv L.model 𝓘(ℝ,Ambient L) f p

def Sphere.lin (A : Sphere L q) (z : A.domain) : Ambient A.domain →L[ℝ] Ambient L :=
  mfderiv A.domain.model L.model A.incl z

theorem branch_tangent (e : LocalCoord L) (u : Branch A x y bad)
    {p : Strip (q-1)} (hp : p ∈ u.φ.source) (he : u.sheet.f p ∈ e.source) :
    (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (e ∘ u.sheet.f) z) ∧
    ∀ w, ∃ v, fderiv ℝ (e ∘ u.sheet.f) p v =
      diffAt e (u.sheet.f p) (A.lin (u.φ p) w) := by
  have ds := u.sheet.embedded.1
  have dc := ds.continuousOn.continuousAt (u.φ.open_source.mem_nhds hp)
  constructor
  · filter_upwards [u.φ.open_source.mem_nhds hp,dc (e.open_source.mem_nhds he)] with z hz hz'
    exact contMDiffAt_iff_contDiffAt.mp ((e.contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds hz')).comp z
        (ds.contMDiffAt (u.φ.open_source.mem_nhds hz)))
  intro w
  obtain ⟨v,hv⟩ := ((u.φ.isLocalDiffeomorphAt _ _ _ hp).mfderivToContinuousLinearEquiv
    (by simp)).surjective w
  refine ⟨v,?_⟩
  have ee := mfderiv_comp p (g := (e : L → Ambient L)) (f := u.sheet.f)
    (e.mdifferentiableAt (by simp) he)
    ((ds.contMDiffAt (u.φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at ee
  refine (DFunLike.congr_fun ee v).trans ?_
  have h : mfderiv 𝓘(ℝ,Strip (q-1)) L.model u.sheet.f p v = A.lin (u.φ p) w := by
    change mfderiv 𝓘(ℝ,Strip (q-1)) L.model (A.incl ∘ u.φ) p v = _
    rw [mfderiv_comp p ((A.embedded.1.1 _).mdifferentiableAt (by simp))
      (u.φ.mdifferentiableAt (by simp) hp)]
    exact congrArg (A.lin (u.φ p)) hv
  exact congrArg (diffAt e (u.sheet.f p)) h

theorem transverse_sum {Z : Set L} (e : LocalCoord L)
    (u : Branch A x y bad) (v : Branch B x y Z)
    {a : Strip (q-1)} {b : Strip (r-1)} (ha : a ∈ u.φ.source) (hb : b ∈ v.φ.source)
    (hit : u.sheet.f a = v.sheet.f b) (he : u.sheet.f a ∈ e.source)
    (tr : ∀ z, transverse A.domain L A.incl B.toStratum z) :
    ∀ z : Ambient L, ∃ l m, fderiv ℝ (e ∘ u.sheet.f) a l + fderiv ℝ (e ∘ v.sheet.f) b m = z := by
  intro z
  obtain ⟨w,hw⟩ := ((e.isLocalDiffeomorphAt _ _ _ he).mfderivToContinuousLinearEquiv
    (by simp)).surjective z
  have top := tr (u.φ a) (v.φ b) hit
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hij⟩ := Submodule.mem_sup.mp
    (show w ∈ _ from top.symm ▸ (show w ∈ (⊤ : Submodule ℝ (Ambient L)) from trivial))
  obtain ⟨l,hl⟩ := (branch_tangent e u ha he).2 i
  obtain ⟨m,hm⟩ := (branch_tangent e v hb (hit ▸ he)).2 j
  refine ⟨l,m,?_⟩
  rw [hl,hm,← hit,← map_add]
  change A.lin (u.φ a) i + B.lin (v.φ b) j = w at hij
  rw [hij]
  exact hw

section AddChart
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem local_add {f : E → G} {g : F → G} {x : E} {y : F}
    (c : G) (df : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u)
    (dg : ∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ g v)
    (dim : Module.finrank ℝ G = Module.finrank ℝ E + Module.finrank ℝ F)
    (onto : ∀ z, ∃ i j, fderiv ℝ f x i + fderiv ℝ g y j = z) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E × F) 𝓘(ℝ,G) ∞ (fun p => f p.1 + g p.2 - c) (x,y) := by
  let D := ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E F)) +
    ((fderiv ℝ g y).comp (ContinuousLinearMap.snd ℝ E F))
  have sur : Function.Surjective D.toLinearMap := by
    intro z
    obtain ⟨i,j,h⟩ := onto z
    exact ⟨(i,j),h⟩
  have eq : Module.finrank ℝ (E × F) = Module.finrank ℝ G := by
    rw [Module.finrank_prod,dim]
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur,sur⟩).toContinuousLinearEquiv
  apply localDiffeomorph_between_spaces (i := i)
  · filter_upwards [continuousAt_fst.eventually df,continuousAt_snd.eventually dg] with z hz hz'
    exact ((hz.comp z contDiffAt_fst).add (hz'.comp z contDiffAt_snd)).sub contDiffAt_const
  · have a := (df.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have b := (dg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact ((a.comp (f := Prod.fst) (x,y) hasFDerivAt_fst).add
      (b.comp (f := Prod.snd) (x,y) hasFDerivAt_snd)).sub_const c
end AddChart

/-- Local product coordinates matching the two supplied strip parametrizations. -/
theorem crossing_product {Z : Set L} (u : Branch A x y bad) (v : Branch B x y Z)
    (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : L.dim = q+r)
    (tr : ∀ z, transverse A.domain L A.incl B.toStratum z)
    {a : Strip (q-1)} {b : Strip (r-1)} (ha : a ∈ u.φ.source) (hb : b ∈ v.φ.source)
    (hit : u.sheet.f a = v.sheet.f b) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,Strip (q-1) × Strip (r-1)) L.model
        (Strip (q-1) × Strip (r-1)) L ∞,
      (a,b) ∈ Φ.source ∧ (∀ᶠ z in 𝓝 a, Φ (z,b) = u.sheet.f z) ∧
      (∀ᶠ w in 𝓝 b, Φ (a,w) = v.sheet.f w) := by
  have inside := A.inside (u.sub (mem_image_of_mem _ ha))
  obtain ⟨e,ex,_⟩ := ambient_chart inside
  have ey : v.sheet.f b ∈ e.source := hit ▸ ex
  have d : Module.finrank ℝ (Ambient L) = Module.finrank ℝ (Strip (q-1)) +
      Module.finrank ℝ (Strip (r-1)) := by
    simp [Strip,Block,Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod]
    omega
  let F := fun z : Strip (q-1) × Strip (r-1) =>
    e (u.sheet.f z.1) + e (v.sheet.f z.2) - e (u.sheet.f a)
  have hf : IsLocalDiffeomorphAt 𝓘(ℝ,Strip (q-1) × Strip (r-1))
      𝓘(ℝ,Ambient L) ∞ F (a,b) := local_add _ (branch_tangent e u ha ex).1
        (branch_tangent e v hb ey).1 d (transverse_sum e u v ha hb hit ex tr)
  have he : F (a,b) ∈ e.target := by
    change e (u.sheet.f a) + e (v.sheet.f b) - e (u.sheet.f a) ∈ e.target
    rw [← hit,add_sub_cancel_right]
    exact e.toPartialEquiv.map_source ex
  have localE := e.symm.isLocalDiffeomorphAt _ _ _ he
  obtain ⟨Φ,hΦ,eq⟩ := hf.comp L.model L localE
  refine ⟨Φ,hΦ,?_,?_⟩
  · have c : ContinuousAt (fun z => (z,b)) a := continuousAt_id.prodMk continuousAt_const
    have cu := u.sheet.embedded.1.continuousOn.continuousAt (u.φ.open_source.mem_nhds ha)
    filter_upwards [c (Φ.open_source.mem_nhds hΦ),cu (e.open_source.mem_nhds ex)] with z hz h
    rw [← eq (show (z,b) ∈ Φ.source from hz)]
    change e.symm (e (u.sheet.f z) + e (v.sheet.f b) - e (u.sheet.f a)) = _
    rw [← hit,add_sub_cancel_right]
    exact e.toPartialEquiv.left_inv h
  · have c : ContinuousAt (fun w => (a,w)) b := continuousAt_const.prodMk continuousAt_id
    have cv := v.sheet.embedded.1.continuousOn.continuousAt (v.φ.open_source.mem_nhds hb)
    filter_upwards [c (Φ.open_source.mem_nhds hΦ),cv (e.open_source.mem_nhds ey)] with w hw h
    rw [← eq (show (a,w) ∈ Φ.source from hw)]
    change e.symm (e (u.sheet.f a) + e (v.sheet.f w) - e (u.sheet.f a)) = _
    rw [add_sub_cancel_left]
    exact e.toPartialEquiv.left_inv h

/-- Near an endpoint h = ±1 the two arc parameters are separated by
y/(t+h). This quotient vanishes on the horizontal edge and equals
t-h on the parabolic edge. -/
def splitCorner (p q : ℕ) (h : ℝ) :
    PartialDiffeomorph 𝓘(ℝ,Box p q) 𝓘(ℝ,Strip p × Strip q)
      (Box p q) (Strip p × Strip q) ∞ where
  source := {z | z.1.1 + h ≠ 0}
  target := {z | z.1.1 + z.2.1 ≠ 0}
  toFun z := ((z.1.1 - z.1.2/(z.1.1+h),z.2.1),(h+z.1.2/(z.1.1+h),z.2.2))
  invFun z := ((z.1.1+z.2.1-h,(z.2.1-h)*(z.1.1+z.2.1)),z.1.2,z.2.2)
  map_source' z hz := by
    change z.1.1 + h ≠ 0 at hz
    change z.1.1 - z.1.2/(z.1.1+h) + (h+z.1.2/(z.1.1+h)) ≠ 0
    intro he; apply hz; linarith
  map_target' z hz := by
    change z.1.1 + z.2.1 ≠ 0 at hz
    change z.1.1 + z.2.1 - h + h ≠ 0
    rwa [sub_add_cancel]
  left_inv' z hz := by
    change z.1.1 + h ≠ 0 at hz
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · dsimp; ring
    · dsimp; field_simp; ring
  right_inv' z hz := by
    change z.1.1 + z.2.1 ≠ 0 at hz
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · dsimp; rw [sub_add_cancel,mul_div_cancel_right₀ _ hz]; ring
    · dsimp; rw [sub_add_cancel,mul_div_cancel_right₀ _ hz]; ring
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  contMDiffOn_toFun := by
    intro z hz
    change z.1.1 + h ≠ 0 at hz
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mpr
    fun_prop (disch := exact hz)
  contMDiffOn_invFun := by
    apply ContMDiff.contMDiffOn
    apply contMDiff_iff_contDiff.mpr
    fun_prop

theorem splitCorner_first (p q : ℕ) (h t : ℝ) (z : Block p) :
    splitCorner p q h (arc 0 t,z,0) = ((t,z),(h,0)) := by
  simp [splitCorner,arc]

theorem splitCorner_second (p q : ℕ) (h t : ℝ) (hh : h ∈ ({-1,1} : Set ℝ))
    (ht : t+h ≠ 0) (w : Block q) :
    splitCorner p q h (arc height t,0,w) = ((h,0),(t,w)) := by
  have e : height t / (t+h) = t-h := by
    rw [div_eq_iff ht]
    unfold height
    rcases (show h = -1 ∨ h = 1 from hh) with rfl|rfl <;> ring
  simp [splitCorner,arc,e]

abbrev Corner (L : Manifold) (p q : ℕ) :=
  PartialDiffeomorph 𝓘(ℝ,Box p q) L.model (Box p q) L ∞

def Models (a : Sheet L q) (b : Sheet L r) (h : ℝ) (C : Corner L q r) : Prop :=
  (arc 0 h,0,0) ∈ C.source ∧
    (∀ᶠ z in 𝓝 ((h,0) : Strip q), C (arc 0 z.1,z.2,0) = a.f z) ∧
    (∀ᶠ z in 𝓝 ((h,0) : Strip r), C (arc height z.1,0,z.2) = b.f z)

theorem PairStrips.corner (p : PairStrips A B x y bad)
    (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : L.dim = q+r)
    (tr : ∀ z, transverse A.domain L A.incl B.toStratum z)
    (h : ℝ) (hh : h ∈ ({-1,1} : Set ℝ)) :
    ∃ C, Models p.first.sheet p.second.sheet h C := by
  have hI : h ∈ Icc (-1 : ℝ) 1 := by
    rcases (show h = -1 ∨ h = 1 from hh) with rfl|rfl <;> norm_num
  have hn : h+h ≠ 0 := by
    rcases (show h = -1 ∨ h = 1 from hh) with rfl|rfl <;> norm_num
  have hit : p.first.sheet.f (h,0) = p.second.sheet.f (h,0) := by
    rcases (show h = -1 ∨ h = 1 from hh) with rfl|rfl
    · exact p.first.left.trans p.second.left.symm
    · exact p.first.right.trans p.second.right.symm
  obtain ⟨Φ,hΦ,ha,hb⟩ := crossing_product p.first p.second hq hr dim tr
    (p.first.line h hI) (p.second.line h hI) hit
  let c := splitCorner (q-1) (r-1) h
  refine ⟨c.trans Φ,⟨hn,?_⟩,?_,?_⟩
  · change c (arc 0 h,0,0) ∈ Φ.source
    rw [show c (arc 0 h,0,0) = _ from splitCorner_first (q-1) (r-1) h h 0]
    exact hΦ
  · filter_upwards [ha] with z hz
    change Φ (splitCorner (q-1) (r-1) h (arc 0 z.1,z.2,0)) = _
    rw [splitCorner_first]
    exact hz
  · have near : ∀ᶠ z in 𝓝 ((h,0) : Strip (r-1)), z.1+h ≠ 0 :=
      (continuousAt_fst.add continuousAt_const).eventually (eventually_ne_nhds hn)
    filter_upwards [hb,near] with z hz nz
    change Φ (splitCorner (q-1) (r-1) h (arc height z.1,0,z.2)) = _
    rw [splitCorner_second _ _ _ _ hh nz]
    exact hz
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L P : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}

open private Complement.T Complement.compactT Complement.put from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_2

abbrev LensChart (P : Manifold) := PartialDiffeomorph 𝓘(ℝ,Plane) P.model Plane P ∞

theorem lens_surface :
    ∃ P : Manifold, CompactSpace P ∧ P.dim = 2 ∧ P.model.boundary P = ∅ ∧
      ∃ e : LensChart P, lens ⊆ e.source := by
  let P := Complement.T
  let := P.charts
  have hi (x : P) : x ∈ P.model.interior P := by
    have hr : range P.model = univ := by
      exact Set.range_eq_univ.mpr (fun y => ⟨⟨y,mem_univ _⟩,rfl⟩)
    change P.model.IsInteriorPoint x
    rw [ModelWithCorners.IsInteriorPoint,hr,interior_univ]
    trivial
  have bd : P.model.boundary P = ∅ :=
    eq_empty_of_forall_notMem fun x =>
      (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hi x)
  let x := Complement.put (0,0)
  obtain ⟨e,ex,_⟩ := ambient_chart (hi x)
  let R : Plane ≃L[ℝ] Ambient P := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Plane,Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod,show P.dim = 2 from rfl])
  have h : ContinuousAt (fun z => e x + R z) 0 := by fun_prop
  have hn := e.open_target.mem_nhds (e.toPartialEquiv.map_source ex)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp
    (h (by simpa using hn : e.target ∈ 𝓝 (e x + R 0)))
  let a := affineChart R 0 (e x) (ε/2) (by positivity)
  refine ⟨P,Complement.compactT,rfl,bd,a.toPartialDiffeomorph.trans e.symm,?_⟩
  intro z hz
  refine ⟨trivial,?_⟩
  apply hε
  have hl : z.1^2 - 1 ≤ z.2 := hz.1
  have hu : z.2 ≤ 0 := hz.2
  have hnorm : ‖z‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
      (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
  rw [Metric.mem_ball,dist_zero_right,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ε/2)]
  nlinarith

theorem chart_extension [CompactSpace P] (e : LensChart P) (sub : lens ⊆ e.source) :
    ∃ R : C(P,Plane), ∃ V : Set P, IsOpen V ∧ e '' lens ⊆ V ∧ V ⊆ e.target ∧
      EqOn R e.symm V := by
  have hc := compact_lens.image_of_continuousOn (e.contMDiffOn.continuousOn.mono sub)
  obtain ⟨V,op,hv,ht⟩ := normal_exists_closure_subset hc.isClosed e.open_target
    (image_subset_iff.mpr fun _ h => e.toPartialEquiv.map_source (sub h))
  let g : C(closure V,Plane) :=
    ⟨_,(e.symm.contMDiffOn.continuousOn.mono ht).domRestrict⟩
  obtain ⟨R,hr⟩ := g.exists_restrict_eq isClosed_closure
  exact ⟨R,V,op,hv,subset_closure.trans ht,fun x hx =>
    DFunLike.congr_fun hr ⟨x,subset_closure hx⟩⟩

theorem patch_comp (e : LensChart P) (sub : lens ⊆ e.source) {g : P → L}
    (hg : Embedding P L g) : Patch L (g ∘ e) lens := by
  have sm := ContMDiff.comp_contMDiffOn hg.1.1 e.contMDiffOn_toFun
  refine ⟨sm.mono sub,?_,?_⟩
  · let := isCompact_iff_compactSpace.mp compact_lens
    exact ((sm.mono sub).continuousOn.domRestrict).isClosedEmbedding
      (fun x y h => Subtype.ext (e.toPartialEquiv.injOn (sub x.property) (sub y.property)
        (hg.2.injective h))) |>.isEmbedding
  · intro x hx
    have ex := sub hx
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (lens_unique x hx))
      ((sm.contMDiffAt (e.open_source.mem_nhds ex)).mdifferentiableAt (by simp)),
      mfderiv_comp x ((hg.1.1 _).mdifferentiableAt (by simp)) (e.mdifferentiableAt (by simp) ex)]
    exact (hg.1.2 _).comp
      ((e.isLocalDiffeomorphAt _ _ _ ex).mfderivToContinuousLinearEquiv (by simp)).injective

/-- A relative embedding theorem for the actual cornered lens. A continuous
map on the plane is frozen on C, including a neighborhood of both edges.
It stays away from the closed belt set on K, including when q = 2. -/
theorem embed_lens (hn : 5 ≤ L.dim) (hd : q+3 ≤ L.dim) (s : Fin r → Sphere L q)
    {D : Plane → L} (cd : Continuous D) (inside : range D ⊆ L.model.interior L)
    {C K : Set Plane} (cc : IsCompact C) (cl : C ⊆ lens)
    (ck : IsCompact K) (kl : K ⊆ lens)
    {V : Set Plane} (ov : IsOpen V) (cv : C ⊆ V)
    (sm : ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D V)
    (inj : InjOn D C) (imm : ∀ z ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D z))
    {belts : Set L} (closed : IsClosed belts) (miss : ∀ z ∈ K, D z ∉ belts) :
    ∃ F : Plane → L, Patch L F lens ∧ F '' lens ⊆ L.model.interior L ∧
      EqOn F D C ∧ (∀ z ∈ K, F z ∉ belts) ∧
      ∀ z ∈ lens, z ∉ C → F z ∉ unionOf s := by
  obtain ⟨P,comp,dim,bd,e,sub⟩ := lens_surface
  obtain ⟨R,U,ou,eu,ut,er⟩ := chart_extension e sub
  let f : P → L := D ∘ R
  have re (z : Plane) (hz : z ∈ lens) : R (e z) = z :=
    (er (eu (mem_image_of_mem _ hz))).trans (e.toPartialEquiv.left_inv (sub hz))
  have fe (z : Plane) (hz : z ∈ lens) : f (e z) = D z := congrArg D (re z hz)
  have reg : ContMDiffOn P.model 𝓘(ℝ,Plane) ∞ R U :=
    (e.symm.contMDiffOn.mono ut).congr er
  have near : ∃ W, IsOpen W ∧ e '' C ⊆ W ∧ ContMDiffOn P.model L.model ∞ f W := by
    refine ⟨U ∩ R ⁻¹' V,ou.inter (ov.preimage R.continuous),?_,
      sm.comp (reg.mono inter_subset_left) (fun z h => h.2)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨eu (mem_image_of_mem _ (cl hz)),show R (e z) ∈ V by rw [re z (cl hz)]; exact cv hz⟩
  have fi : InjOn f (e '' C) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
    rw [fe _ (cl ha),fe _ (cl hb)] at eq
    exact congrArg e (inj ha hb eq)
  have fm : ∀ x ∈ e '' C, Function.Injective (mfderiv P.model L.model f x) := by
    rintro _ ⟨a,ha,rfl⟩
    have h := eu (mem_image_of_mem e (cl ha))
    have de := reg.contMDiffAt (ou.mem_nhds h)
    have hd' : ContMDiffAt 𝓘(ℝ,Plane) L.model ∞ D (R (e a)) := by
      rw [re _ (cl ha)]
      exact sm.contMDiffAt (ov.mem_nhds (cv ha))
    have he : R =ᶠ[𝓝 (e a)] e.symm := eventually_of_mem (ou.mem_nhds h) (fun _ hx => er hx)
    have ri : Function.Injective (mfderiv P.model 𝓘(ℝ,Plane) R (e a)) := by
      rw [he.mfderiv_eq]
      exact ((e.symm.isLocalDiffeomorphAt _ _ _ (ut h)).mfderivToContinuousLinearEquiv
        (by simp)).injective
    unfold f
    rw [mfderiv_comp _ (hd'.mdifferentiableAt (by simp)) (de.mdifferentiableAt (by simp))]
    have di : Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D (R (e a))) := by
      rw [re _ (cl ha)]
      exact imm _ ha
    exact di.comp ri
  let O := (Prod.snd ⁻¹' (L.model.interior L)) ∩ ((e '' K) ×ˢ belts)ᶜ
  have oi : IsOpen (L.model.interior L) := L.model.isOpen_interior (n := ∞) (by simp)
  have ok : IsOpen O := (oi.preimage continuous_snd).inter
    (((ck.image_of_continuousOn (e.contMDiffOn.continuousOn.mono
      (kl.trans sub))).isClosed.prod closed).isOpen_compl)
  have graph : ∀ z, (z,f z) ∈ O := by
    intro z
    refine ⟨inside (mem_range_self (R z)),?_⟩
    rintro ⟨⟨w,hw,hz⟩,h⟩
    change e w = z at hz
    subst z
    exact miss _ hw (fe _ (kl hw) ▸ (show f (e w) ∈ belts from h))
  have cC := (cc.image_of_continuousOn (e.contMDiffOn.continuousOn.mono (cl.trans sub))).isClosed
  obtain ⟨g,eg,fg,gg,gs⟩ := embed_filling P L dim hn hd s f (cd.comp R.continuous)
    (range_subset_iff.mpr fun z => inside (mem_range_self (R z))) _ cC (by rw [bd]; simp)
    near fi fm O ok graph
  refine ⟨g ∘ e,patch_comp e sub eg,?_,?_,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (gg (e z)).1
  · exact fun z hz => (fg (mem_image_of_mem _ hz)).trans (fe z (cl hz))
  · exact fun z hz hm => (gg (e z)).2 ⟨mem_image_of_mem _ hz,hm⟩
  · intro z hz hn
    apply gs (e z)
    rintro ⟨a,ha,h⟩
    exact hn (e.toPartialEquiv.injOn (sub (cl ha)) (sub hz) h ▸ ha)
end IndexGeometry.TOP08.Belt

open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

/-- Conditions on a single edge of the frozen collar, independent of how
its inside boundary is filled. -/
structure Along (u : Branch A x y bad) (D : Plane → L) (C : Set Plane) (g : ℝ → ℝ) : Prop where
  near : ∀ t ∈ Icc (-1:ℝ) 1, arc g t ∈ lens ∧ C ∈ 𝓝[lens] (arc g t)
  meet : ∀ z ∈ C, D z ∈ range A.incl → z ∈ arc g '' Icc (-1) 1
  trace : ∀ t ∈ Icc (-1:ℝ) 1, D (arc g t) = u.sheet.f (t,0) ∧
    ∀ (v : Plane) (w : Block (q-1)),
      HEq (mfderivWithin 𝓘(ℝ,Plane) L.model D lens (arc g t) v)
        (mfderiv 𝓘(ℝ,Strip (q-1)) L.model u.sheet.f (t,0) (0,w)) → w = 0

theorem Along.contact {u : Branch A x y bad} {D F : Plane → L}
    {C : Set Plane} {g : ℝ → ℝ} (a : Along u D C g)
    (eq : EqOn F D C) (av : ∀ z ∈ lens, z ∉ C → F z ∉ range A.incl) :
    Contact A u.sheet F g := by
  have ec (t) (h : t ∈ Icc (-1 : ℝ) 1) : arc g t ∈ C :=
    mem_of_mem_nhdsWithin (a.near t h).1 (a.near t h).2
  have ft (t) (h : t ∈ Icc (-1 : ℝ) 1) :
      F (arc g t) = u.sheet.f (t,0) :=
    (eq (ec t h)).trans (a.trace t h).1
  refine ⟨u.sub,chartSheet_remote A u.φ u.line,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hit⟩
      have k : z ∈ C := Classical.byContradiction (fun hn => av _ hz hn hit)
      obtain ⟨t,ht,rfl⟩ := a.meet _ k (eq k ▸ hit)
      exact ⟨t,ht,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨mem_image_of_mem F (a.near t ht).1,
        u.sub ⟨_,u.line t ht,(ft t ht).symm⟩⟩
  · intro t ht
    refine ⟨ft t ht,?_⟩
    intro v w e
    have he : F =ᶠ[𝓝[lens] arc g t] D := eventually_of_mem (a.near t ht).2
      (fun _ hz => eq hz)
    rw [he.mfderivWithin_eq (eq (ec t ht))] at e
    exact (a.trace t ht).2 v w e

variable {M : Manifold} {W : Type} [TopologicalSpace W] {k : ℕ}

/-- Only continuity of the extension is used off V. K is the compact
inner portion on which the graph must stay in the belt complement. -/
structure Filled (P : Passage M L W q r) (i : Fin r) (others : Fin k → Sphere L q)
    (p : PairStrips A (P.belts i) x y (forbidden P i others)) where
  D : Plane → L
  continuous : Continuous D
  inside : range D ⊆ L.model.interior L
  C : Set Plane
  K : Set Plane
  cc : IsCompact C
  ck : IsCompact K
  cover : C ∪ K = lens
  V : Set Plane
  opened : IsOpen V
  contains : C ⊆ V
  smooth : ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D V
  inj : InjOn D C
  immersion : ∀ z ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D z)
  first : Along p.first D C 0
  second : Along p.second D C height
  away : ∀ z ∈ C, D z ∉ forbidden P i others
  miss : ∀ z ∈ K, D z ∉ unionOf P.belts

theorem Filled.remove {P : Passage M L W q r} {i : Fin r} {others : Fin k → Sphere L q}
    {p : PairStrips A (P.belts i) x y (forbidden P i others)} (f : Filled P i others p)
    (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (tr : ∀ z, transverse A.domain L A.incl (P.belts i).toStratum z)
    (opp : Opposite p.first.sheet p.second.sheet) :
    Removal A (P.belts i) (forbidden P i others) x y := by
  let s : Fin (k+1) → Sphere L q := Fin.cons A others
  have eq : unionOf s = range A.incl ∪ unionOf others := by
    unfold unionOf
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    rfl
  have cl : f.C ⊆ lens := f.cover ▸ subset_union_left
  have kl : f.K ⊆ lens := f.cover ▸ subset_union_right
  obtain ⟨F,patch,inside,fix,miss,av⟩ := embed_lens hn hd s f.continuous f.inside
    f.cc cl f.ck kl f.opened f.contains f.smooth f.inj f.immersion (union_closed P.belts) f.miss
  rw [eq] at av
  have clear (z) (hz : z ∈ lens) (nc : z ∉ f.C) : F z ∉ unionOf P.belts :=
    miss _ ((show z ∈ f.C ∪ f.K from f.cover.symm ▸ hz).resolve_left nc)
  have a := f.first.contact fix (fun z hz nc h => av z hz nc (.inl h))
  have b := f.second.contact fix (fun z hz nc h => clear z hz nc (mem_iUnion.mpr ⟨i,h⟩))
  have dis : Disjoint (F '' lens) (forbidden P i others) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hit
    by_cases h : z ∈ f.C
    · exact f.away z h (fix h ▸ hit)
    rcases hit with hit|hit
    · exact av z hz h (.inr hit)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hit
    obtain ⟨_,hj⟩ := mem_iUnion.mp hj
    exact clear z hz h (mem_iUnion.mpr ⟨j,hj⟩)
  have dim : L.dim = q+(L.dim-q) := by omega
  have h := isolate_disk hq (by omega) dim patch inside a b opp
    (finite_crossings dim tr) (forbidden_closed P i others) dis
  rw [((a.trace (-1) (by norm_num)).1.trans p.first.left),
    ((a.trace 1 (by norm_num)).1.trans p.first.right)] at h
  exact h
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
local notation "I" => unitInterval

def above : Path ((-1,0) : Plane) (1,0) where
  toFun t := arc 0 (segment t)
  continuous_toFun := by unfold segment arc; fun_prop
  source' := by simp [arc,segment]
  target' := by norm_num [arc,segment]

def below : Path ((-1,0) : Plane) (1,0) where
  toFun t := arc height (segment t)
  continuous_toFun := by unfold segment arc height; fun_prop
  source' := by norm_num [arc,segment,height]
  target' := by norm_num [arc,segment,height]

def rimLoop := above.trans below.symm

theorem rimLoop_mem (t : I) : rimLoop t ∈ rim := by
  have h : rimLoop t ∈ range rimLoop := mem_range_self _
  rw [rimLoop,Path.trans_range,Path.symm_range] at h
  rcases h with ⟨s,e⟩|⟨s,e⟩
  · exact .inl ⟨_,segment_mem s,e⟩
  · exact .inr ⟨_,segment_mem s,e⟩

theorem rim_frontier : frontier lens ⊆ rim := by
  intro z hz
  have l := frontier_subset_closure hz
  rw [compact_lens.isClosed.closure_eq] at l
  have lo : height z.1 ≤ z.2 := l.1
  have hi : z.2 ≤ 0 := l.2
  have zt : z.1 ∈ Icc (-1 : ℝ) 1 := by
    unfold height at lo
    constructor <;> nlinarith
  rcases hi.eq_or_lt with e|h
  · exact .inl ⟨_,zt,Prod.ext rfl e.symm⟩
  rcases lo.eq_or_lt with e|k
  · exact .inr ⟨_,zt,Prod.ext rfl e⟩
  apply False.elim
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  have op : IsOpen {p : Plane | height p.1 < p.2 ∧ p.2 < 0} :=
    (isOpen_lt (by unfold height; fun_prop) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)
  exact mem_of_superset (op.mem_nhds (show height z.1 < z.2 ∧ z.2 < 0 from ⟨k,h⟩))
    (fun _ hw => ⟨hw.1.le,hw.2.le⟩)

theorem segment_onto (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ∃ t, segment t = x :=
  ⟨⟨(x+1)/2,by constructor <;> linarith [hx.1,hx.2]⟩,by
    change 2*((x+1)/2)-1 = x
    ring⟩

def squeeze (t : I × I) : Plane :=
  (segment t.2,t.1.val * height (segment t.2))

theorem squeeze_mem (t : I × I) : squeeze t ∈ lens := by
  have h : height (segment t.2) ≤ 0 := (in_lens _ (segment_mem t.2)).1.1
  exact ⟨by change height (segment t.2) ≤ t.1.val * height (segment t.2)
            nlinarith [t.1.property.2],mul_nonpos_of_nonneg_of_nonpos t.1.property.1 h⟩

def squash : C(I × I, ↥lens) :=
  ⟨fun t => ⟨squeeze t,squeeze_mem t⟩,by
    apply Continuous.subtype_mk
    unfold squeeze segment height
    fun_prop⟩

theorem squash_onto : Function.Surjective squash := by
  rintro ⟨⟨x,y⟩,h⟩
  change height x ≤ y ∧ y ≤ 0 at h
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    unfold height at h
    constructor <;> nlinarith [h.1,h.2]
  obtain ⟨t,ht⟩ := segment_onto _ hx
  have e : ∃ a : I, a.val * height x = y := by
    rcases (h.1.trans h.2).eq_or_lt with e|lt
    · exact ⟨0,by simp; linarith [h.1,h.2]⟩
    · exact ⟨⟨y / height x,div_nonneg_of_nonpos h.2 lt.le,
        (div_le_iff_of_neg lt).mpr (by simpa using h.1)⟩,div_mul_cancel₀ _ lt.ne⟩
  obtain ⟨a,ha⟩ := e
  refine ⟨(a,t),Subtype.ext ?_⟩
  change (segment t,a.val * height (segment t)) = (x,y)
  rw [ht,ha]

theorem squeeze_factors {X : Type} [TopologicalSpace X] {a b : X}
    {α β : Path a b} (H : α.Homotopy β) : Function.FactorsThrough H squash := by
  rintro ⟨s,u⟩ ⟨t,v⟩ e
  have eq : (segment u,s.val * height (segment u)) =
      (segment v,t.val * height (segment v)) := congrArg Subtype.val e
  have uv : segment u = segment v := congrArg Prod.fst eq
  have w : u = v := Subtype.ext (by unfold segment at uv; linarith)
  subst v
  have m : s.val * height (segment u) = t.val * height (segment u) := congrArg Prod.snd eq
  by_cases z : height (segment u) = 0
  · have ex : u.val = 0 ∨ u.val = 1 := by
      unfold height segment at z
      have p : u.val * (u.val - 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp p).imp_right sub_eq_zero.mp
    rcases ex with ex|ex
    · rw [show u = 0 from Subtype.ext ex,H.source,H.source]
    · rw [show u = 1 from Subtype.ext ex,H.target,H.target]
  · rw [show s = t from Subtype.ext (mul_right_cancel₀ z m)]

theorem cap {X : Type} [TopologicalSpace X] {a b : X} (α β : Path a b)
    (h : (α.trans β.symm).Homotopic (.refl _)) :
    ∃ f : C(↥lens,X), (∀ t, f ⟨above t,(in_lens _ (segment_mem t)).1⟩ = α t) ∧
      (∀ t, f ⟨below t,(in_lens _ (segment_mem t)).2⟩ = β t) := by
  have ab : α.Homotopic β :=
    (((Path.Homotopic.trans_refl α).symm.trans
      ((Path.Homotopic.refl α).hcomp (Path.Homotopic.symm_trans β).symm)).trans
      (Path.Homotopic.trans_assoc α β.symm β).symm).trans
      ((h.hcomp (.refl _)).trans (.refl_trans β))
  obtain ⟨H⟩ := ab
  have q := squash.continuous.isClosedMap.isQuotientMap squash.continuous squash_onto
  let f := q.lift H.toHomotopy.toContinuousMap (squeeze_factors H)
  have hf (z : I × I) : f (squash z) = H z :=
    DFunLike.congr_fun (q.lift_comp H.toHomotopy.toContinuousMap (squeeze_factors H)) z
  refine ⟨f,fun t => ?_,fun t => ?_⟩
  · refine (congrArg f (show _ = squash (0,t) from Subtype.ext ?_)).trans
      ((hf (0,t)).trans (H.apply_zero t))
    change arc 0 (segment t) = squeeze (0,t)
    simp [arc,squeeze]
  · refine (congrArg f (show _ = squash (1,t) from Subtype.ext ?_)).trans
      ((hf (1,t)).trans (H.apply_one t))
    change arc height (segment t) = squeeze (1,t)
    simp [arc,squeeze]
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
local notation "I" => unitInterval

theorem run_rim {X : Type} [TopologicalSpace X] {a b : X} {α β : Path a b}
    {f : Plane → X} (top : ∀ t, f (above t) = α t) (bot : ∀ t, f (below t) = β t)
    (t : I) : f (rimLoop t) = α.trans β.symm t := by
  rw [rimLoop,Path.trans_apply,Path.trans_apply]
  split
  · exact top _
  · exact bot _

theorem rim_paths {u : Branch A x y bad} {Z : Set L} {v : Branch B x y Z}
    {D : Plane → L} {C} (a : Along u D C 0) (b : Along v D C height) (t : I) :
    D (rimLoop t) = u.path.trans v.path.symm t :=
  run_rim (fun s => (a.trace _ (segment_mem s)).1)
    (fun s => (b.trace _ (segment_mem s)).1) t

variable {M : Manifold} {W : Type} [TopologicalSpace W] {k : ℕ}

theorem cap_on_core [ConnectedSpace M]
    (P : Passage M L W q r) (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (hi : IsoOnLoops P.incoming) {i : Fin r} (label : SameLabel P.upper A (P.belts i) x y)
    (p : PairStrips A (P.belts i) x y bad)
    {D : Plane → L} {C} (a : Along p.first D C 0) (b : Along p.second D C height)
    (h : Plane ≃ₜ Plane) (cd : ContinuousOn D (h '' rim))
    (miss : ∀ z ∈ rim, D (h z) ∉ unionOf P.belts)
    (H : C(I × I,L)) (start : ∀ t, H (0,t) = D (h (rimLoop t)))
    (finish : ∀ t, H (1,t) = D (rimLoop t)) (seam : ∀ t, H (t,0) = H (t,1)) :
    ∃ G : C(↥lens,↥((unionOf P.belts)ᶜ)), ∀ z : ↥lens, z.val ∈ rim → (G z).val = D (h z.val) := by
  let S := (unionOf P.belts)ᶜ
  have z0 : ((-1,0) : Plane) ∈ rim := .inl ⟨-1,by norm_num,rfl⟩
  have z1 : ((1,0) : Plane) ∈ rim := .inl ⟨1,by norm_num,rfl⟩
  let l : ↥S := ⟨_,miss _ z0⟩
  let r' : ↥S := ⟨_,miss _ z1⟩
  let lift (γ : Path ((-1,0) : Plane) (1,0)) (rγ : ∀ t, γ t ∈ rim) : Path l r' := {
    toFun := fun t => ⟨_,miss _ (rγ t)⟩
    continuous_toFun := (cd.comp_continuous (h.continuous.comp γ.continuous)
      (fun t => mem_image_of_mem h (rγ t))).subtype_mk _
    source' := Subtype.ext (congrArg (D ∘ h) γ.source)
    target' := Subtype.ext (congrArg (D ∘ h) γ.target) }
  let α := lift above (fun t => .inl ⟨_,segment_mem t,rfl⟩)
  let β := lift below (fun t => .inr ⟨_,segment_mem t,rfl⟩)
  have edge (t : I) : D (h (rimLoop t)) = (α.trans β.symm t).val := by
    rw [rimLoop,Path.trans_apply,Path.trans_apply]
    split <;> rfl
  have null := collar_fill P hn hq hd hi label p.first.path p.second.path
    (p.first.range_path.trans p.first.sub) (p.second.range_path.trans p.second.sub)
    (α.trans β.symm) ⟨H,fun t => (start t).trans (edge t),
      fun t => (finish t).trans (rim_paths a b t)⟩ seam
  obtain ⟨G,gt,gb⟩ := cap α β null
  refine ⟨G,?_⟩
  rintro ⟨z,hz⟩ (⟨w,hw,e⟩|⟨w,hw,e⟩)
  · obtain ⟨t,rfl⟩ := segment_onto w hw
    change arc 0 (segment t) = z at e
    subst z
    exact congrArg Subtype.val (gt t)
  · obtain ⟨t,rfl⟩ := segment_onto w hw
    change arc height (segment t) = z at e
    subst z
    exact congrArg Subtype.val (gb t)

theorem glue_cap {S : Set L} (h : Plane ≃ₜ Plane) (D : Plane → L)
    (cd : ContinuousOn D (interior (h '' lens))ᶜ)
    (G : C(↥lens,↥(Sᶜ))) (agree : ∀ z : ↥lens, z.val ∈ rim → (G z).val = D (h z.val)) :
    ∃ F : Plane → L, Continuous F ∧ EqOn F D (interior (h '' lens))ᶜ ∧
      ∀ z ∈ h '' lens, F z ∉ S := by
  classical
  let K := h '' lens
  have ck : IsClosed K := (compact_lens.image h.continuous).isClosed
  let f : Plane → L := fun z => if hz : h.symm z ∈ lens then (G ⟨_,hz⟩).val else D z
  have eq (z : Plane) (hz : h.symm z ∈ lens) : f z = (G ⟨h.symm z,hz⟩).val := dite_eq_left hz
  have hk (z : Plane) (hz : z ∈ K) : h.symm z ∈ lens := by
    obtain ⟨a,ha,rfl⟩ := hz
    rwa [h.symm_apply_apply]
  have cf : ContinuousOn f K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e : ↥K → ↥lens := fun z => ⟨h.symm z.val,hk _ z.property⟩
    have ce : Continuous e := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp (G.continuous.comp ce)).congr fun z =>
      (eq _ (hk _ z.property)).symm
  have same (z) (hz : z ∈ frontier K) : f z = D z := by
    have k : z ∈ K := ck.frontier_subset hz
    have w : h.symm z ∈ rim := by
      apply rim_frontier
      rw [show frontier K = h '' frontier lens from (h.image_frontier _).symm] at hz
      obtain ⟨a,ha,rfl⟩ := hz
      rwa [h.symm_apply_apply]
    rw [eq _ (hk _ k),agree _ w,h.apply_symm_apply]
  refine ⟨K.piecewise f D,continuous_piecewise same (ck.closure_eq.symm ▸ cf)
    (by rw [closure_compl]; exact cd),?_,?_⟩
  · intro z hz
    by_cases a : z ∈ K
    · exact (piecewise_eq_of_mem _ _ _ a).trans (same z ⟨subset_closure a,hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ a
  · intro z hz
    rw [piecewise_eq_of_mem _ _ _ hz,eq _ (hk z hz)]
    exact (G _).property
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

def Pushes (L : Manifold) (S K : Set L) : Prop :=
  ∃ f : C(L,L), EqOn f id S ∧ MapsTo f K (L.model.interior L) ∧
    ∀ z, f z = z ∨ f z ∈ L.model.interior L ∩ Sᶜ

theorem push_compact {S K : Set L} (cs : IsClosed S) (si : S ⊆ L.model.interior L)
    (ck : IsCompact K) : Pushes L S K := by
  classical
  apply ck.induction_on (p := Pushes L S)
  · exact ⟨ContinuousMap.id L,(fun _ _ => rfl),fun _ h => h.elim, fun _ => .inl rfl⟩
  · rintro a b ab ⟨f,eq,h,m⟩
    exact ⟨f,eq,h.mono_left ab,m⟩
  · rintro a b ⟨f,ef,hf,mf⟩ ⟨g,eg,hg,mg⟩
    refine ⟨g.comp f,fun z hz => (congrArg g (ef hz)).trans (eg hz),?_,?_⟩
    · intro z hz
      change g (f z) ∈ _
      rcases mg (f z) with egf|h
      · rw [egf]
        rcases hz with u|u
        · exact hf u
        rcases mf z with e|h
        · rw [e] at egf ⊢; exact egf ▸ hg u
        · exact h.1
      · exact h.1
    · intro z
      change g (f z) = z ∨ g (f z) ∈ _
      rcases mg (f z) with egf|h
      · rw [egf]; exact mf z
      · exact .inr h
  intro x _
  have oi := L.model.isOpen_interior (M := L) (n := ∞) (by simp)
  by_cases xi : x ∈ L.model.interior L
  · exact ⟨_,mem_nhdsWithin_of_mem_nhds (oi.mem_nhds xi),ContinuousMap.id L,
      (fun _ _ => rfl),fun _ h => h,fun _ => .inl rfl⟩
  have nx : x ∈ Sᶜ := fun h => xi (si h)
  let e := extChartAt L.model x
  have sx : x ∈ e.source := mem_extChartAt_source _
  have ht : e.target ∩ e.symm ⁻¹' Sᶜ ∈ 𝓝[range L.model] (e x) := by
    have a : e.symm (e x) ∈ Sᶜ := by rwa [e.left_inv sx]
    have b := (continuousOn_extChartAt_symm (I := L.model) x _ (e.map_source sx)).preimage_mem_nhdsWithin
      (cs.isOpen_compl.mem_nhds a)
    exact inter_mem (extChartAt_target_mem_nhdsWithin x)
      (nhdsWithin_le_of_mem (extChartAt_target_mem_nhdsWithin x) b)
  obtain ⟨U,ou,xu,us⟩ := mem_nhdsWithin.mp ht
  have hu := ou.mem_nhds xu
  obtain ⟨v,hv⟩ := L.model.nonempty_interior
  let g : ℝ × L → Ambient L := fun p => p.1 • v + (1-p.1) • e p.2
  have cg : ContinuousAt g (0,x) :=
    (continuousAt_fst.smul continuousAt_const).add
      ((continuousAt_const.sub continuousAt_fst).smul ((continuousAt_extChartAt (I := L.model) x).comp (f := @Prod.snd ℝ L) (x := ((0:ℝ),x)) continuousAt_snd))
  have gu : g ⁻¹' U ∈ 𝓝 ((0:ℝ),x) := cg.preimage_mem_nhds (by simpa [g] using hu)
  obtain ⟨T,ht,V,hv',tv⟩ := mem_nhds_prod_iff.mp gu
  obtain ⟨d,dp,dt⟩ := Metric.mem_nhds_iff.mp ht
  have es : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have := L.model.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace L.dim L.kind) L
  obtain ⟨B,bx,cb,bs⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hv' (inter_mem es (cs.isOpen_compl.mem_nhds nx)))
  have xb := mem_interior_iff_mem_nhds.mpr bx
  obtain ⟨b,b0,b1,br⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr (not_not.mpr xb))
  let a := fun z => min (d/2) 1 * b z
  have ca : Continuous a := continuous_const.mul b.continuous
  have pos : 0 < min (d/2) 1 := by positivity
  have ab (z) : a z ∈ Icc 0 1 := ⟨mul_nonneg pos.le (br z).1,
    (mul_le_of_le_one_right pos.le (br z).2).trans (min_le_right _ _)⟩
  let w := fun z => g (a z,z)
  have wu (z) (hz : z ∈ B) : w z ∈ U := by
    apply tv (show (a z,z) ∈ T ×ˢ V from ⟨dt ?_,(bs hz).1⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (ab z).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right pos.le (br z).2)
      ((min_le_left _ _).trans_lt (by linarith))
  have er (z) (hz : z ∈ B) : e z ∈ range L.model :=
    extChartAt_target_subset_range x (e.map_source (bs hz).2.1)
  have ok (z) (hz : z ∈ B) : w z ∈ e.target ∩ e.symm ⁻¹' Sᶜ :=
    us ⟨wu z hz,L.model.convex_range (interior_subset hv) (er z hz)
      (ab z).1 (sub_nonneg.mpr (ab z).2) (by ring)⟩
  let f := B.piecewise (e.symm ∘ w) id
  have zero (z) (hz : z ∈ B) (ha : a z = 0) : (e.symm ∘ w) z = z := by
    simpa [w,g,ha] using e.left_inv (bs hz).2.1
  have cf : Continuous f := by
    apply continuous_piecewise
    · intro z hz
      apply zero z (cb.frontier_subset hz)
      exact mul_eq_zero_of_right _ (b0 (show z ∈ (interior B)ᶜ from hz.2))
    · rw [cb.closure_eq]
      apply (continuousOn_extChartAt_symm x).comp _ (fun z hz => (ok z hz).1)
      exact (ca.continuousOn.smul continuousOn_const).add
        ((continuousOn_const.sub ca.continuousOn).smul
          ((continuousOn_extChartAt x).mono (fun z hz => (bs hz).2.1)))
    · exact continuousOn_id
  have moves (z) (az : 0 < a z) : f z ∈ L.model.interior L ∩ Sᶜ := by
    have hz : z ∈ B := by
      by_contra hn
      have e0 : b z = 0 := b0 (fun h => hn (interior_subset h))
      simp [a,e0] at az
    rw [show f z = e.symm (w z) from piecewise_eq_of_mem _ _ _ hz]
    refine ⟨?_,(ok z hz).2⟩
    apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := L.model) (n := ∞)
      (by simp) (chart_mem_atlas _ x) (by rw [← extChartAt_source L.model]; exact e.map_target (ok z hz).1)).mpr
    change e (e.symm (w z)) ∈ interior e.target
    rw [e.right_inv (ok z hz).1]
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (inter_mem
      (ou.mem_nhds (wu z hz))
      (mem_interior_iff_mem_nhds.mp (show w z ∈ interior (range L.model) from
        L.model.convex_range.combo_interior_self_mem_interior hv (er z hz) az
          (sub_nonneg.mpr (ab z).2) (by ring)))) (fun _ h => (us h).1))
  have ax : 0 < a x := by
    have eq : b x = 1 := b1 (mem_singleton _)
    simpa [a,eq] using pos
  refine ⟨_,mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const ca).mem_nhds ax),
    ⟨f,cf⟩,fun z hz => piecewise_eq_of_notMem _ _ _ (fun h => (bs h).2.2 hz),
    fun z hz => (moves z hz).1,?_⟩
  intro z
  rcases (ab z).1.eq_or_lt with h|h
  · left
    by_cases hz : z ∈ B
    · exact (piecewise_eq_of_mem _ _ _ hz).trans (zero z hz h.symm)
    · exact piecewise_eq_of_notMem _ _ _ hz
  · exact .inr (moves z h)
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
local notation "I" => unitInterval
variable {M : Manifold} {W : Type} [TopologicalSpace W] {k : ℕ}

theorem Along.congr {u : Branch A x y bad} {D F : Plane → L}
    {C : Set Plane} {g : ℝ → ℝ} (a : Along u D C g) (eq : EqOn F D C) :
    Along u F C g := by
  refine ⟨a.near,fun z hz hit => a.meet z hz (eq hz ▸ hit),?_⟩
  intro t ht
  have h := mem_of_mem_nhdsWithin (a.near t ht).1 (a.near t ht).2
  refine ⟨(eq h).trans (a.trace t ht).1,?_⟩
  intro v w e
  have he : F =ᶠ[𝓝[lens] arc g t] D := eventually_of_mem (a.near t ht).2
    (fun _ hz => eq hz)
  rw [he.mfderivWithin_eq (eq h)] at e
  exact (a.trace t ht).2 v w e

/-- Data on the outer band of the lens. Its inner edge is a copy of
the rim. The map on the open core can be arbitrary. -/
structure Band (P : Passage M L W q r) (i : Fin r) (others : Fin k → Sphere L q)
    (p : PairStrips A (P.belts i) x y (forbidden P i others)) where
  D : Plane → L
  C : Set Plane
  K : Set Plane
  cc : IsCompact C
  ck : IsCompact K
  cover : C ∪ K = lens
  V : Set Plane
  opened : IsOpen V
  contains : C ⊆ V
  smooth : ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D V
  inj : InjOn D C
  immersion : ∀ z ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D z)
  first : Along p.first D C 0
  second : Along p.second D C height
  away : ∀ z ∈ C, D z ∉ forbidden P i others
  h : Plane ≃ₜ Plane
  outside : ContinuousOn D (interior (h '' lens))ᶜ
  inside : MapsTo D (interior (h '' lens))ᶜ (L.model.interior L)
  separated : Disjoint V (h '' lens)
  clear : ∀ z ∈ K, z ∉ h '' lens → D z ∉ unionOf P.belts
  edgeCont : ContinuousOn D (h '' rim)
  edgeClear : ∀ z ∈ rim, D (h z) ∉ unionOf P.belts
  sweep : C(I × I,Plane)
  start : ∀ t, sweep (0,t) = h (rimLoop t)
  finish : ∀ t, sweep (1,t) = rimLoop t
  seam : ∀ t, sweep (t,0) = sweep (t,1)
  ext : ∀ z, sweep z ∉ interior (h '' lens)

theorem Band.fill [ConnectedSpace M] {P : Passage M L W q r} {i : Fin r}
    {others : Fin k → Sphere L q} {p : PairStrips A (P.belts i) x y (forbidden P i others)}
    (b : Band P i others p) (hn : 5 ≤ L.dim) (hq : 2 ≤ q) (hd : q+3 ≤ L.dim)
    (hi : IsoOnLoops P.incoming) (label : SameLabel P.upper A (P.belts i) x y) :
    Nonempty (Filled P i others p) := by
  have := L.model.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace L.dim L.kind) L
  obtain ⟨G,agree⟩ := cap_on_core P hn hq hd hi label p b.first b.second b.h b.edgeCont
    b.edgeClear ⟨b.D ∘ b.sweep,b.outside.comp_continuous b.sweep.continuous b.ext⟩
    (fun t => congrArg b.D (b.start t)) (fun t => congrArg b.D (b.finish t))
    (fun t => congrArg b.D (b.seam t))
  obtain ⟨F,cf,ef,mf⟩ := glue_cap b.h b.D b.outside G agree
  have out : b.V ⊆ (interior (b.h '' lens))ᶜ :=
    fun _ hz h => disjoint_left.mp b.separated hz (interior_subset h)
  have ins : F '' b.C ⊆ L.model.interior L := by
    rintro _ ⟨z,hz,rfl⟩
    have ho := out (b.contains hz)
    rw [ef ho]
    exact b.inside ho
  obtain ⟨U,ou,cu,ui⟩ := normal_exists_closure_subset (b.cc.image cf).isClosed
    (L.model.isOpen_interior (n := ∞) (by simp)) ins
  obtain ⟨g,eg,hg,mg⟩ := push_compact (isClosed_closure.union (union_closed P.belts))
    (union_subset ui (union_inside P.belts)) ((compact_lens.image b.h.continuous).image cf)
  let J := g ∘ F
  have inside : range J ⊆ L.model.interior L := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : z ∈ b.h '' lens
    · exact hg (mem_image_of_mem F hz)
    rcases mg (F z) with e|h
    · have ho : z ∈ (interior (b.h '' lens))ᶜ := fun h => hz (interior_subset h)
      change g (F z) ∈ _
      rw [e,ef ho]
      exact b.inside ho
    · exact h.1
  let V := b.V ∩ F ⁻¹' U
  have ov : IsOpen V := b.opened.inter (ou.preimage cf)
  have cv : b.C ⊆ V := fun _ hz => ⟨b.contains hz,cu (mem_image_of_mem F hz)⟩
  have ev : EqOn J b.D V := fun _ hz =>
    (eg (.inl (subset_closure hz.2))).trans (ef (out hz.1))
  have ec := ev.mono cv
  refine ⟨⟨J,g.continuous.comp cf,inside,b.C,b.K,b.cc,b.ck,b.cover,V,ov,cv,
    (b.smooth.mono inter_subset_left).congr ev,?_,?_,b.first.congr ec,b.second.congr ec,
    fun z hz hit => b.away z hz (ec hz ▸ hit),?_⟩⟩
  · exact fun _ hz _ hw e => b.inj hz hw ((ec hz).symm.trans (e.trans (ec hw)))
  · intro z hz
    have he : J =ᶠ[𝓝 z] b.D := eventually_of_mem (ov.mem_nhds (cv hz)) fun _ h => ev h
    rw [he.mfderiv_eq]
    exact b.immersion z hz
  · intro z hz
    change g (F z) ∉ _
    rcases mg (F z) with e|h
    · rw [e]
      by_cases h : z ∈ b.h '' lens
      · exact mf z h
      rw [ef (show z ∈ (interior (b.h '' lens))ᶜ from fun he => h (interior_subset he))]
      exact b.clear z hz h
    · exact fun m => h.2 (.inr m)

end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

def level (z : Plane) : ℝ :=
  max (2*(z.2+1/2)) (Real.sqrt ((z.2+1/2)^2+2*z.1^2) - (z.2+1/2))

theorem continuous_level : Continuous level := by unfold level; fun_prop

def scale (r : ℝ) (z : Plane) : Plane := (r*z.1,r*(z.2+1/2)-1/2)

theorem scale_one (z : Plane) : scale 1 z = z := by simp [scale]
theorem scale_mul (a b : ℝ) (z : Plane) : scale a (scale b z) = scale (a*b) z := by
  simp [scale,mul_assoc]

theorem level_scale {a : ℝ} (ha : 0 ≤ a) (z : Plane) : level (scale a z) = a * level z := by
  unfold level scale
  dsimp
  rw [sub_add_cancel,show (a*(z.2+1/2))^2+2*(a*z.1)^2 =
    a^2*((z.2+1/2)^2+2*z.1^2) by ring,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha,
    mul_max_of_nonneg _ _ ha,mul_sub]
  ring_nf

theorem level_lens (z : Plane) : z ∈ lens ↔ level z ≤ 1 := by
  change z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0 ↔ _
  rw [level,max_le_iff]
  have e := Real.sq_sqrt (show 0 ≤ (z.2+1/2)^2+2*z.1^2 by positivity)
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by nlinarith [sq_nonneg z.1]⟩
  · rintro ⟨h,k⟩
    exact ⟨by nlinarith [Real.sqrt_nonneg ((z.2+1/2)^2+2*z.1^2)],by linarith⟩

theorem level_rim (z : Plane) : z ∈ rim ↔ level z = 1 := by
  have e := Real.sq_sqrt (show 0 ≤ (z.2+1/2)^2+2*z.1^2 by positivity)
  constructor
  · intro h
    have h' : z.1 ∈ Icc (-1:ℝ) 1 ∧ (z.2 = 0 ∨ z.2 = z.1^2-1) := by
      rcases h with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact ⟨ht,.inl rfl⟩
      · exact ⟨ht,.inr rfl⟩
    obtain ⟨⟨h1,h2⟩,k⟩ := h'
    refine le_antisymm ((level_lens z).mp (show z.1^2-1 ≤ z.2 ∧ z.2 ≤ 0 from by
      rcases k with k|k <;> constructor <;> nlinarith)) ?_
    unfold level
    rcases k with k|k
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by nlinarith [Real.sqrt_nonneg ((z.2+1/2)^2+2*z.1^2)])
  intro h
  obtain ⟨a,b⟩ : z.1^2-1 ≤ z.2 ∧ z.2 ≤ 0 := (level_lens z).mpr h.le
  have t : z.1 ∈ Icc (-1:ℝ) 1 := by constructor <;> nlinarith
  unfold level at h
  rcases max_choice (2*(z.2+1/2)) (Real.sqrt ((z.2+1/2)^2+2*z.1^2) - (z.2+1/2)) with c|c
  · exact .inl ⟨_,t,Prod.ext rfl (show (0:ℝ) = z.2 by linarith)⟩
  · rw [c] at h
    have d := congrArg (fun a : ℝ => a^2)
      (show Real.sqrt ((z.2+1/2)^2+2*z.1^2) = 1+(z.2+1/2) by linarith)
    exact .inr ⟨_,t,Prod.ext rfl (show z.1^2-1 = z.2 by nlinarith)⟩

def zoom {a : ℝ} (ha : 0 < a) : Plane ≃ₜ Plane where
  toFun := scale a
  invFun := scale a⁻¹
  left_inv z := by rw [scale_mul,inv_mul_cancel₀ ha.ne',scale_one]
  right_inv z := by rw [scale_mul,mul_inv_cancel₀ ha.ne',scale_one]
  continuous_toFun := by unfold scale; fun_prop
  continuous_invFun := by unfold scale; fun_prop

theorem zoom_lens {a : ℝ} (ha : 0 < a) (z : Plane) :
    z ∈ zoom ha '' lens ↔ level z ≤ a := by
  constructor
  · rintro ⟨w,h,rfl⟩
    rw [show zoom ha w = scale a w from rfl,level_scale ha.le]
    exact mul_le_of_le_one_right ha.le ((level_lens _).mp h)
  · intro h
    refine ⟨scale a⁻¹ z,(level_lens _).mpr ?_,(zoom ha).apply_symm_apply z⟩
    rw [level_scale (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha,mul_one]
    exact h

theorem zoom_outer {a : ℝ} (ha : 0 < a) (z : Plane) :
    z ∉ interior (zoom ha '' lens) ↔ a ≤ level z := by
  have eq : zoom ha '' lens = {z | level z ≤ a} := Set.ext (zoom_lens ha)
  constructor
  · intro h
    by_contra! lt
    exact h (interior_maximal (fun z hz => (zoom_lens ha z).mpr (le_of_lt hz))
      (isOpen_lt continuous_level continuous_const) lt)
  intro h m
  have c : Continuous (fun b : ℝ => scale b z) := by unfold scale; fun_prop
  have n : ∀ᶠ b in 𝓝[>] (1:ℝ), scale b z ∈ zoom ha '' lens :=
    mem_nhdsWithin_of_mem_nhds (c.continuousAt.preimage_mem_nhds
      (show zoom ha '' lens ∈ 𝓝 (scale 1 z) by rwa [scale_one,← mem_interior_iff_mem_nhds]))
  obtain ⟨b,hb,m⟩ := (eventually_mem_nhdsWithin.and n).exists
  change 1 < b at hb
  have k := (zoom_lens ha _).mp m
  rw [level_scale (by linarith : 0 ≤ b)] at k
  nlinarith

theorem band_width {U : Set Plane} (ou : IsOpen U) (ru : rim ⊆ U) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ z, a ≤ level z → level z ≤ b → z ∈ U := by
  have c : Continuous (fun p : ℝ × Plane => scale p.1 p.2) := by unfold scale; fun_prop
  obtain ⟨X,Y,ox,_,hx,hy,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (1:ℝ)))
    rim_compact (ou.preimage c) (by
      rintro ⟨a,z⟩ ⟨ha,hz⟩
      change a = 1 at ha
      change scale a z ∈ U
      rw [ha,scale_one]; exact ru hz)
  obtain ⟨d,dp,dx⟩ := Metric.mem_nhds_iff.mp (ox.mem_nhds (hx (mem_singleton _)))
  let r := min (d/2) (1/2)
  have rp : 0 < r := by unfold r; positivity
  have rd : r < d := (min_le_left _ _).trans_lt (by linarith)
  have rs : r ≤ 1/2 := min_le_right _ _
  refine ⟨1-r,1+r,by linarith,by linarith,by linarith,?_⟩
  intro z l u
  have p : 0 < level z := by linarith
  have k : scale (level z)⁻¹ z ∈ rim := by
    rw [level_rim,level_scale (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']
  have m : level z ∈ X := dx (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have t : scale (level z) (scale (level z)⁻¹ z) ∈ U :=
    h (show (level z,scale (level z)⁻¹ z) ∈ X ×ˢ Y from ⟨m,hy k⟩)
  rwa [scale_mul,mul_inv_cancel₀ p.ne',scale_one] at t
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {M : Manifold} {W : Type} [TopologicalSpace W] {k : ℕ}

structure RimMap (p : PairStrips A B x y bad) where
  D : Plane → L
  U : Set Plane
  opened : IsOpen U
  contains : rim ⊆ U
  inside : MapsTo D U (L.model.interior L)
  smooth : ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D U
  inj : InjOn D U
  immersion : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D z)
  first : Along p.first D (U ∩ lens) 0
  second : Along p.second D (U ∩ lens) height
  away : ∀ z ∈ U, D z ∉ bad

theorem Along.narrow {u : Branch A x y bad} {D F : Plane → L}
    {C E : Set Plane} {g : ℝ → ℝ} (a : Along u D C g)
    (sub : E ⊆ C) (near : ∀ z ∈ rim, E ∈ 𝓝[lens] z)
    (gr : arc g '' Icc (-1) 1 ⊆ rim) (eq : EqOn F D E) :
    Along u F E g :=
  (show Along u D E g from ⟨fun t ht => ⟨(a.near t ht).1,near _ (gr ⟨t,ht,rfl⟩)⟩,
    fun z hz => a.meet z (sub hz),a.trace⟩).congr eq

theorem RimMap.band {P : Passage M L W q r} {i : Fin r} {others : Fin k → Sphere L q}
    {p : PairStrips A (P.belts i) x y (forbidden P i others)}
    (d : RimMap p) : Nonempty (Band P i others p) := by
  obtain ⟨a,b,ap,al,bl,w⟩ := band_width d.opened d.contains
  obtain ⟨c,ac,cl⟩ := exists_between al
  let R := fun z => scale (b / max b (level z)) z
  have bp : 0 < b := by linarith
  have mb (z : Plane) : 0 < max b (level z) := lt_of_lt_of_le bp (le_max_left _ _)
  have cr : Continuous R := by
    have ct : Continuous (fun z => b / max b (level z)) :=
      continuous_const.div (continuous_const.max continuous_level) (fun z => (mb z).ne')
    exact (ct.mul continuous_fst).prodMk ((ct.mul (continuous_snd.add continuous_const)).sub
      continuous_const)
  have same (z) (hz : level z ≤ b) : R z = z := by
    unfold R; rw [max_eq_left hz,div_self bp.ne',scale_one]
  have inU : MapsTo R (interior (zoom ap '' lens))ᶜ d.U := by
    intro z hz
    have lo := (zoom_outer ap z).mp hz
    rcases le_total (level z) b with h|h
    · rw [same z h]; exact w _ lo h
    have h' : 0 < level z := bp.trans_le h
    have eq : level (R z) = b := by
      unfold R
      rw [max_eq_right h,level_scale (div_nonneg bp.le h'.le),div_mul_cancel₀ _ h'.ne']
    exact w _ (by rw [eq]; linarith) eq.le
  let C := lens ∩ {z | c ≤ level z}
  let K := lens ∩ {z | level z ≤ c}
  let V := {z | a < level z} ∩ {z | level z < b}
  have ov : IsOpen V := (isOpen_lt continuous_const continuous_level).inter
    (isOpen_lt continuous_level continuous_const)
  have cv : C ⊆ V := fun z hz => ⟨ac.trans_le hz.2,lt_of_le_of_lt ((level_lens z).mp hz.1) bl⟩
  have vu : V ⊆ d.U := fun z hz => w z (le_of_lt hz.1) (le_of_lt hz.2)
  have cu : C ⊆ d.U ∩ lens := fun z hz => ⟨vu (cv hz),hz.1⟩
  have near (z) (hz : z ∈ rim) : C ∈ 𝓝[lens] z :=
    inter_mem_nhdsWithin _ (mem_of_superset (continuous_level.continuousAt
      (lt_mem_nhds (show c < level z by rw [(level_rim z).mp hz]; exact cl)))
      (fun w h => show c ≤ level w from le_of_lt h))
  let F := d.D ∘ R
  have ev : EqOn F d.D V := fun z hz => congrArg d.D (same z (le_of_lt hz.2))
  have ec := ev.mono cv
  have cf : ContinuousOn F (interior (zoom ap '' lens))ᶜ :=
    d.smooth.continuousOn.comp cr.continuousOn inU
  have miss (z) (l : a ≤ level z) (u : level z < 1) : F z ∉ unionOf P.belts := by
    have hu := w z l (u.trans bl).le
    change d.D (R z) ∉ _
    rw [same _ (u.trans bl).le]
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : j = i
    · subst j
      have h := d.second.meet z ⟨hu,(level_lens z).mpr u.le⟩ hj
      exact u.ne ((level_rim _).mp (.inr h))
    exact d.away z hu (.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨e,hj⟩⟩))
  have edge (z) (hz : z ∈ rim) : level (zoom ap z) = a := by
    change level (scale a z) = _
    rw [level_scale ap.le,(level_rim _).mp hz,mul_one]
  let s := fun t : unitInterval => a + t.val*(1-a)
  have cs : Continuous s := by unfold s; fun_prop
  let H : C(unitInterval × unitInterval,Plane) :=
    ⟨fun z => scale (s z.1) (rimLoop z.2),by unfold scale; fun_prop⟩
  refine ⟨⟨F,C,K,compact_lens.inter_right (isClosed_le continuous_const continuous_level),
    compact_lens.inter_right (isClosed_le continuous_level continuous_const),?_,V,ov,cv,
    (d.smooth.mono vu).congr ev,?_,?_,d.first.narrow cu near subset_union_left ec,
    d.second.narrow cu near subset_union_right ec,fun z hz h => d.away z (cu hz).1 (ec hz ▸ h),
    zoom ap,cf,d.inside.comp inU,?_,?_,cf.mono ?_,fun z hz =>
      miss _ (edge z hz).ge ((edge z hz).trans_lt al),H,?_,?_,?_,?_⟩⟩
  · ext z
    exact ⟨fun h => h.elim And.left And.left, fun h => (le_total c (level z)).imp
      (fun l => ⟨h,l⟩) (fun u => ⟨h,u⟩)⟩
  · exact fun _ hz _ hw e => d.inj (cu hz).1 (cu hw).1 ((ec hz).symm.trans (e.trans (ec hw)))
  · intro z hz
    have he : F =ᶠ[𝓝 z] d.D := eventually_of_mem (ov.mem_nhds (cv hz)) fun _ h => ev h
    rw [he.mfderiv_eq]
    exact d.immersion z (cu hz).1
  · exact disjoint_left.mpr fun z hz h => (not_lt.mpr ((zoom_lens ap z).mp h)) hz.1
  · intro z hz h
    exact miss _ (le_of_not_ge (fun k => h ((zoom_lens ap z).mpr k))) (lt_of_le_of_lt hz.2 cl)
  · rintro _ ⟨z,hz,rfl⟩
    exact (zoom_outer ap _).mpr (edge z hz).ge
  · intro t
    change scale (s 0) _ = scale a _
    simp [s]
  · intro t
    change scale (s 1) _ = _
    rw [show s 1 = 1 by simp [s],scale_one]
  · intro t
    exact congrArg (scale (s t)) (rimLoop.source.trans rimLoop.target.symm)
  · intro z
    have l : a ≤ s z.1 := le_add_of_nonneg_right (mul_nonneg z.1.property.1 (by linarith))
    apply (zoom_outer ap _).mpr
    change a ≤ level (scale (s z.1) (rimLoop z.2))
    rw [level_scale (ap.le.trans l),(level_rim _).mp (rimLoop_mem z.2),mul_one]
    exact l
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}

def side (g : ℝ → ℝ) := arc g '' Icc (-1) 1

theorem Along.point {u : Branch A x y bad} {D : Plane → L} {C} {g}
    (a : Along u D C g) {z : Plane} (hz : z ∈ side g) : D z ∈ u.sheet.points := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨_,u.line t ht,(a.trace t ht).1.symm⟩

theorem Along.injective {u : Branch A x y bad} {D : Plane → L} {C} {g}
    (a : Along u D C g) : InjOn D (side g) := by
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ e
  rw [(a.trace s hs).1,(a.trace t ht).1] at e
  have eq : (s,(0 : Block (q-1))) = (t,0) := congrArg Subtype.val
    (u.sheet.embedded.2.1.injective (a₁ := ⟨_,u.line _ hs⟩) (a₂ := ⟨_,u.line _ ht⟩) e)
  exact congrArg (arc g) (congrArg Prod.fst eq)

theorem Along.endpoint {u : Branch A x y bad} {D : Plane → L} {C} {g}
    (a : Along u D C g) {z : Plane} (h : z ∈ side g) (e : D z ∈ ({x,y} : Set L)) :
    z ∈ arc g '' ({-1,1} : Set ℝ) := by
  rcases (show D z = x ∨ D z = y from e) with e|e
  · have ht : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    exact ⟨_,Or.inl rfl,a.injective ⟨_,ht,rfl⟩ h (((a.trace _ ht).1.trans u.left).trans e.symm)⟩
  · have ht : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    exact ⟨_,Or.inr rfl,a.injective ⟨_,ht,rfl⟩ h (((a.trace _ ht).1.trans u.right).trans e.symm)⟩

theorem Along.zone {u : Branch A x y bad} {D : Plane → L} {C} {g}
    (a : Along u D C g) (ct : ∀ z ∈ rim, ContinuousAt D z)
    (only : ∀ z ∈ rim, D z ∈ range A.incl → z ∈ side g) :
    ∃ U : Set Plane, IsOpen U ∧ rim ⊆ U ∧
      ∀ V : Set Plane, IsOpen V → rim ⊆ V → V ⊆ U → side g ⊆ rim → Along u D (V ∩ lens) g := by
  let T := {z | z ∈ lens → D z ∈ range A.incl → z ∈ side g}
  refine ⟨interior T,isOpen_interior,?_,?_⟩
  · intro z hz
    rw [mem_interior_iff_mem_nhds]
    by_cases h : D z ∈ range A.incl
    · obtain ⟨t,ht,rfl⟩ := only z hz h
      obtain ⟨U,hu,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (a.near t ht).2
      exact mem_of_superset hu (fun w hw hl => a.meet w (sub ⟨hw,hl⟩))
    · exact mem_of_superset (ct z hz ((sphere_closed A).isOpen_compl.mem_nhds h))
        (fun w hw _ hit => False.elim (hw hit))
  · intro V ov rv vu gr
    refine ⟨fun t ht => ⟨(a.near t ht).1,inter_mem
      (mem_nhdsWithin_of_mem_nhds (ov.mem_nhds (rv (gr ⟨t,ht,rfl⟩)))) self_mem_nhdsWithin⟩,
      fun z hz => (show z ∈ T from interior_subset (vu hz.1)) hz.2,a.trace⟩

/-- Differential conditions only along the two closed arcs, with no
choice of a uniform width or an inner boundary. -/
structure RimGerms (p : PairStrips A B x y bad) where
  D : Plane → L
  first : ∃ C, Along p.first D C 0
  second : ∃ E, Along p.second D E height
  localPatch : ∀ z ∈ rim, ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
    ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D U ∧ InjOn D U ∧
    ∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D w)

theorem RimGerms.shrink {p : PairStrips A B x y bad} (d : RimGerms p)
    (closed : IsClosed bad) : Nonempty (RimMap p) := by
  obtain ⟨C,a⟩ := d.first
  obtain ⟨E,b⟩ := d.second
  have ca (z) (hz : z ∈ rim) : ContinuousAt d.D z := by
    obtain ⟨U,o,h,s,_⟩ := d.localPatch z hz
    exact s.continuousOn.continuousAt (o.mem_nhds h)
  have cross (z : Plane) (hit : d.D z ∈ range A.incl ∩ range B.incl)
      (hz : z ∈ rim) : d.D z ∈ ({x,y} : Set L) := by
    by_contra n
    rcases hz with h|h
    · exact disjoint_left.mp p.first.avoids (a.point h) (.inl ⟨hit,n⟩)
    · exact disjoint_left.mp p.second.avoids (b.point h) (.inl ⟨hit,n⟩)
  have top (z) (hz : z ∈ rim) (h : d.D z ∈ range A.incl) : z ∈ side 0 := by
    rcases hz with m|m
    · exact m
    obtain ⟨t,ht,rfl⟩ := b.endpoint m (cross z ⟨h,p.second.sub (b.point m)⟩ (.inr m))
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl
    · exact ⟨-1,by norm_num,by norm_num [arc,height]⟩
    · exact ⟨1,by norm_num,by norm_num [arc,height]⟩
  have bot (z) (hz : z ∈ rim) (h : d.D z ∈ range B.incl) : z ∈ side height := by
    rcases hz with m|m
    · obtain ⟨t,ht,rfl⟩ := a.endpoint m (cross z ⟨p.first.sub (a.point m),h⟩ (.inl m))
      rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl
      · exact ⟨-1,by norm_num,by norm_num [arc,height]⟩
      · exact ⟨1,by norm_num,by norm_num [arc,height]⟩
    · exact m
  have inj : InjOn d.D rim := by
    intro z hz w hw e
    rcases hz with h|h
    · exact a.injective h (top w hw (e ▸ p.first.sub (a.point h))) e
    · exact b.injective h (bot w hw (e ▸ p.second.sub (b.point h))) e
  obtain ⟨U,ou,ru,iu⟩ := injectiveNearCompact rim_compact inj ca (by
    intro z hz
    obtain ⟨V,o,h,_,i,_⟩ := d.localPatch z hz
    exact ⟨V,o.mem_nhds h,i⟩)
  obtain ⟨X,ox,rx,sx⟩ := a.zone ca top
  obtain ⟨Y,oy,ry,sy⟩ := b.zone ca bot
  let T := {z | d.D z ∈ L.model.interior L ∩ badᶜ ∧
    ContMDiffAt 𝓘(ℝ,Plane) L.model ∞ d.D z ∧
    Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model d.D z)}
  have rt : rim ⊆ interior T := by
    intro z hz
    have inZ : d.D z ∈ L.model.interior L ∩ badᶜ := by
      rcases hz with h|h
      · exact ⟨A.inside (p.first.sub (a.point h)),fun k =>
          disjoint_left.mp p.first.avoids (a.point h) (.inr k)⟩
      · exact ⟨B.inside (p.second.sub (b.point h)),fun k =>
          disjoint_left.mp p.second.avoids (b.point h) (.inr k)⟩
    obtain ⟨V,o,h,s,_,i⟩ := d.localPatch z hz
    apply mem_interior_iff_mem_nhds.mpr
    have oi := L.model.isOpen_interior (M := L) (n := ∞) (by simp)
    filter_upwards [o.mem_nhds h,ca z hz ((oi.inter closed.isOpen_compl).mem_nhds inZ)]
      with w hw k
    exact ⟨k,(s w hw).contMDiffAt (o.mem_nhds hw),i w hw⟩
  let V := (U ∩ interior T) ∩ (X ∩ Y)
  have ov : IsOpen V := (ou.inter isOpen_interior).inter (ox.inter oy)
  have rv : rim ⊆ V := subset_inter (subset_inter ru rt) (subset_inter rx ry)
  have vt : V ⊆ T := fun _ h => interior_subset h.1.2
  exact ⟨⟨d.D,V,ov,rv,fun _ h => (vt h).1.1,fun _ h => (vt h).2.1.contMDiffWithinAt,
    iu.mono (fun _ h => h.1.1),fun _ h => (vt h).2.2,
    sx V ov rv (fun _ h => h.2.1) subset_union_left,
    sy V ov rv (fun _ h => h.2.2) subset_union_right,fun _ h => (vt h).1.2⟩⟩
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
open Module

theorem prod_change {m n : ℕ} {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (a a' : Basis (Fin m) ℝ E) (b b' : Basis (Fin n) ℝ F) :
    ((a.prod b).toMatrix (a'.prod b')).det = (a.toMatrix a').det * (b.toMatrix b').det := by
  have eq : (a.prod b).toMatrix (a'.prod b') =
      Matrix.fromBlocks (a.toMatrix a') 0 0 (b.toMatrix b') := by
    ext (i|i) (j|j) <;>
      simp [Basis.toMatrix_apply,Basis.prod_apply,Basis.prod_repr_inl,Basis.prod_repr_inr]
  rw [eq,Matrix.det_fromBlocks_zero₂₁]

theorem push_change {m n : ℕ} {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (a a' : Basis (Fin m) ℝ E) (b b' : Basis (Fin n) ℝ F)
    (c : Frame L x) (e : Fin m ⊕ Fin n ≃ Fin L.dim) :
    let T := (a.prod b).equiv c e
    (c.toMatrix (((a'.prod b').map T).reindex e)).det =
      (a.toMatrix a').det * (b.toMatrix b').det := by
  intro T
  have eq : c.reindex e.symm = (a.prod b).map T := by
    ext j
    rw [Basis.reindex_apply,Basis.map_apply]
    exact ((a.prod b).equiv_apply j c e).symm
  rw [← Matrix.det_reindex_self e.symm]
  have mtx : Matrix.reindex e.symm e.symm (c.toMatrix (((a'.prod b').map T).reindex e)) =
      (c.reindex e.symm).toMatrix ((a'.prod b').map T) := by
    ext i j
    simp [Matrix.reindex_apply,Basis.toMatrix_apply]
  rw [mtx,eq,Basis.toMatrix_map,Basis.coe_map,← Function.comp_assoc,show ⇑T.symm ∘ ⇑T = id from funext T.symm_apply_apply,
    Function.id_comp,prod_change]

theorem Crossing.frames {o : Orientation L} {s : ℝ} (h : Crossing o A B x s)
    {u : A.domain} {v : B.domain} (hu : A.incl u = x) (hv : B.incl v = x)
    (a' : Frame A.domain u) (b' : Frame B.domain v)
    (e : Fin A.domain.dim ⊕ Fin B.domain.dim ≃ Fin L.dim)
    (el : ∀ i, (e (.inl i)).val = i.val)
    (er : ∀ j, (e (.inr j)).val = A.domain.dim+j.val) :
    ∃ c : Frame L x,
      (∀ i, HEq (c (e (.inl i))) (mfderiv A.domain.model L.model A.incl u (a' i))) ∧
      (∀ i, HEq (c (e (.inr i))) (mfderiv B.domain.model L.model B.incl v (b' i))) ∧
      s = o.sign x c * A.orient.sign u a' * B.orient.sign v b' := by
  obtain ⟨u₀,v₀,a,b,c,e₀,hu₀,hv₀,l,r,ha,hb,hs⟩ := h
  have : u₀ = u := A.embedded.2.injective (hu₀.trans hu.symm)
  subst u₀
  have : v₀ = v := B.embedded.2.injective (hv₀.trans hv.symm)
  subst v₀
  have : e₀ = e := by
    ext (i|j)
    · exact (l i).trans (el i).symm
    · exact (r j).trans (er j).symm
  subst e₀
  let T := (a.prod b).equiv c e
  let f : Tangent A.domain u →ₗ[ℝ] Tangent L x := (A.lin u).toLinearMap
  let g : Tangent B.domain v →ₗ[ℝ] Tangent L x := (B.lin v).toLinearMap
  have left : T.toLinearMap.comp (LinearMap.inl ℝ _ _) = f := by
    apply a.ext
    intro i
    have eq := (a.prod b).equiv_apply (.inl i) c e
    rw [Basis.prod_apply] at eq
    exact eq.trans (eq_of_heq (ha i))
  have right : T.toLinearMap.comp (LinearMap.inr ℝ _ _) = g := by
    apply b.ext
    intro i
    have eq := (a.prod b).equiv_apply (.inr i) c e
    rw [Basis.prod_apply] at eq
    exact eq.trans (eq_of_heq (hb i))
  refine ⟨((a'.prod b').map T).reindex e,?_,?_,?_⟩
  · intro i
    rw [Basis.reindex_apply,e.symm_apply_apply,Basis.map_apply,Basis.prod_apply]
    exact heq_of_eq (DFunLike.congr_fun left (a' i))
  · intro i
    rw [Basis.reindex_apply,e.symm_apply_apply,Basis.map_apply,Basis.prod_apply]
    exact heq_of_eq (DFunLike.congr_fun right (b' i))
  · have da : (a.toMatrix a').det ≠ 0 := (a.isUnit_det a').ne_zero
    have db : (b.toMatrix b').det ≠ 0 := (b.isUnit_det b').ne_zero
    rw [o.change _ c,A.orient.change _ a,B.orient.change _ b,push_change a a' b b' c e,hs]
    rcases da.lt_or_gt with l|l <;> rcases db.lt_or_gt with r|r
    · rw [ite_eq_left (mul_pos_of_neg_of_neg l r),ite_eq_right l.not_gt,ite_eq_right r.not_gt]; ring
    · rw [ite_eq_right (mul_neg_of_neg_of_pos l r).not_gt,ite_eq_right l.not_gt,ite_eq_left r]; ring
    · rw [ite_eq_right (mul_neg_of_pos_of_neg l r).not_gt,ite_eq_left l,ite_eq_right r.not_gt]; ring
    · rw [ite_eq_left (mul_pos l r),ite_eq_left l,ite_eq_left r]; ring
end IndexGeometry.TOP08.Belt

open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
open Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Param (L : Manifold) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  PartialDiffeomorph 𝓘(ℝ,E) L.model E L ∞

def paramFrame (φ : Param L E) (e : Basis (Fin L.dim) ℝ E) (z : E) (hz : z ∈ φ.source) :
    Frame L (φ z) :=
  e.map ((φ.isLocalDiffeomorphAt _ _ _ hz).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv

theorem paramFrame_apply (φ : Param L E) (e : Basis (Fin L.dim) ℝ E)
    (z : E) (hz : z ∈ φ.source) (i) :
    paramFrame φ e z hz i = mfderiv 𝓘(ℝ,E) L.model φ z (e i) := rfl

theorem paramFrame_smooth (φ : Param L E) (e : Basis (Fin L.dim) ℝ E)
    {z : E} (hz : z ∈ φ.source) :
    ∃ b : ∀ y : L, Frame L y, FrameOn L φ.target b ∧
      ∀ w (hw : w ∈ φ.source), b (φ w) = paramFrame φ e w hw := by
  classical
  let b : ∀ y : L, Frame L y := fun y =>
    if hy : y ∈ φ.target then paramFrame φ e (φ.symm y) (φ.map_target hy)
    else paramFrame φ e z hz
  have eq (w) (hw : w ∈ φ.source) : b (φ w) = paramFrame φ e w hw := by
    unfold b
    rw [dite_eq_left (φ.map_source hw)]
    have aux (q : E) (hq : q ∈ φ.source) (he : q = w) :
        (paramFrame φ e q hq : Basis (Fin L.dim) ℝ (Ambient L)) = paramFrame φ e w hw := by
      subst q; rfl
    exact aux _ _ (φ.left_inv hw)
  refine ⟨b,?_,eq⟩
  intro i y hy
  let V : ∀ x : E, TangentSpace 𝓘(ℝ,E) x := fun _ => e i
  let v := fun x : E => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) E)
  have dv : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ v (φ.symm y) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have df := φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hy))
  have dg := φ.symm.contMDiffOn_toFun.contMDiffAt (φ.open_target.mem_nhds hy)
  have dt := df.contMDiffAt_tangentMap (X := v (φ.symm y)) (m := ∞) (by simp)
  apply ((dt.comp _ dv).comp y dg).contMDiffWithinAt.congr
  · intro w hw
    change (⟨w,b w i⟩ : TangentBundle L.model L) =
      (⟨φ (φ.symm w),paramFrame φ e (φ.symm w) (φ.map_target hw) i⟩ : TangentBundle L.model L)
    rw [← eq (φ.symm w) (φ.map_target hw)]
    exact congrArg (fun y => (⟨y,b y i⟩ : TangentBundle L.model L)) (φ.right_inv hw).symm
  · change (⟨y,b y i⟩ : TangentBundle L.model L) =
      (⟨φ (φ.symm y),paramFrame φ e (φ.symm y) (φ.map_target hy) i⟩ : TangentBundle L.model L)
    rw [← eq (φ.symm y) (φ.map_target hy)]
    exact congrArg (fun x => (⟨x,b x i⟩ : TangentBundle L.model L)) (φ.right_inv hy).symm

theorem paramFrame_sign (φ : Param L E) (e : Basis (Fin L.dim) ℝ E) (o : Orientation L)
    (γ : ℝ → E) (cg : ContinuousOn γ (Icc 0 1))
    (inφ : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ φ.source) :
    o.sign _ (paramFrame φ e (γ 0) (inφ 0 (by simp))) =
    o.sign _ (paramFrame φ e (γ 1) (inφ 1 (by simp))) := by
  obtain ⟨b,h,eq⟩ := paramFrame_smooth φ e (inφ 0 (by simp))
  let f := fun t => o.sign (φ (γ t)) (b (φ (γ t)))
  have c : ContinuousOn f (Icc 0 1) :=
    (o.continuous _ φ.open_target b h).comp (φ.contMDiffOn_toFun.continuousOn.comp cg
      (fun t ht => inφ t ht)) (fun t ht => φ.map_source (inφ t ht))
  have u (t) : |f t| = 1 := o.unit _ _
  have sign (t) : Real.sign (f t) = f t := by
    rcases le_total 0 (f t) with h|h
    · have eq := (abs_of_nonneg h).symm.trans (u t)
      rw [eq,Real.sign_of_pos one_pos]
    · have eq := (abs_of_nonpos h).symm.trans (u t)
      rw [show f t = -1 by linarith,Real.sign_of_neg (by norm_num : (-1:ℝ) < 0)]
  have s := JointTopology.DFrameBoundary.sign_const c (fun t _ he => by
    have := u t; simp [he] at this)
  rw [sign,sign] at s
  rw [← eq,← eq]
  exact s
end IndexGeometry.TOP08.Belt

open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
open Module

abbrev AxisBasis (A : Sphere L q) := Basis (Fin A.domain.dim) ℝ (Strip (q-1))

theorem axes (A : Sphere L q) (hq : 2 ≤ q) : Nonempty (AxisBasis A) :=
  ⟨((Basis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin (q-1)) ℝ).toBasis).reindex
    (finSumFinEquiv.trans (finCongr (by rw [A.dim]; omega)))⟩

def reflectAxis (q : ℕ) : Strip q ≃ₗ[ℝ] Strip q :=
  (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ _)

theorem reflect_sign (u : Branch A x y bad) (e : AxisBasis A)
    (z : Strip (q-1)) (hz : z ∈ u.φ.source) :
    A.orient.sign _ (paramFrame u.φ (e.map (reflectAxis _)) z hz) =
      -A.orient.sign _ (paramFrame u.φ e z hz) := by
  let R := reflectAxis (q-1)
  have d : R.toLinearMap.det = -1 := by
    change LinearMap.det (((LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toLinearMap).prodMap
      (LinearMap.id (M := Block (q-1)) (R := ℝ))) = _
    rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
    have h : (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toLinearMap =
        (-1:ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext; simp
    rw [h,LinearMap.det_smul,LinearMap.det_id,finrank_self,pow_one,mul_one]
  have m : ((paramFrame u.φ e z hz).toMatrix
      (paramFrame u.φ (e.map R) z hz)).det = -1 := by
    rw [← d,← LinearMap.det_toMatrix e,LinearMap.toMatrix_eq_basisToMatrix]
    unfold paramFrame
    rw [Basis.toMatrix_map,Basis.coe_map,← Function.comp_assoc]
    simp
    rfl
  rw [A.orient.change _ (paramFrame u.φ e z hz),m,ite_eq_right (by norm_num : ¬ (0:ℝ) < -1)]
  ring

theorem strip_sign (u : Branch A x y bad) (e : AxisBasis A) :
    A.orient.sign _ (paramFrame u.φ e (-1,0) (u.line _ (by norm_num))) =
    A.orient.sign _ (paramFrame u.φ e (1,0) (u.line _ (by norm_num))) := by
  have h := paramFrame_sign u.φ e A.orient (fun t => (2*t-1,0)) (by fun_prop)
    (fun t ht => u.line _ (by constructor <;> linarith [ht.1,ht.2]))
  have same (t t' : ℝ) (ht : (t,0) ∈ u.φ.source) (ht' : (t',0) ∈ u.φ.source)
      (eq : t = t') : A.orient.sign _ (paramFrame u.φ e (t,0) ht) =
      A.orient.sign _ (paramFrame u.φ e (t',0) ht') := by subst t; rfl
  exact (same _ _ _ _ (by norm_num)).trans (h.trans (same _ _ _ _ (by norm_num)))

theorem strip_column (u : Branch A x y bad) (e : AxisBasis A)
    {z : Strip (q-1)} (hz : z ∈ u.φ.source) (i) :
    A.lin (u.φ z) (paramFrame u.φ e z hz i) =
      (mfderiv 𝓘(ℝ,Strip (q-1)) L.model u.sheet.f z (e i) : Ambient L) := by
  change _ = (mfderiv 𝓘(ℝ,Strip (q-1)) L.model (A.incl ∘ u.φ) z (e i) : Ambient L)
  rw [mfderiv_comp z ((A.embedded.1.1 _).mdifferentiableAt (by simp))
    (u.φ.mdifferentiableAt (by simp) hz)]
  rfl
end IndexGeometry.TOP08.Belt

open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
open Module

abbrev Raw (L : Manifold) := Basis (Fin L.dim) ℝ (Ambient L)
abbrev Mat (L : Manifold) := Matrix (Fin L.dim) (Fin L.dim) ℝ

def act (b : Raw L) (P : Mat L) (h : P.det ≠ 0) : Raw L :=
  b.map (b.equivFun.trans ((P.toLinearEquiv'
    ((P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)).invertible)).trans b.equivFun.symm))

theorem act_eval (b : Raw L) (P : Mat L) (h : P.det ≠ 0) (v) :
    (act b P h).equivFun.symm v = b.equivFun.symm (P.mulVec v) := by
  rw [act,Basis.map_equivFun]
  change b.equivFun.symm (P.mulVec (b.equivFun (b.equivFun.symm v))) = _
  rw [LinearEquiv.apply_symm_apply]

theorem act_spec (b c : Raw L) (P : Mat L) (h : P.det ≠ 0) (eq : P = b.toMatrix c) :
    act b P h = c := by
  have e (v) : (act b P h).equivFun.symm v = c.equivFun.symm v := by
    rw [act_eval,eq,LinearEquiv.symm_apply_eq]
    obtain ⟨w,rfl⟩ := c.equivFun.surjective v
    rw [LinearEquiv.symm_apply_apply]
    exact c.toMatrix_mulVec_repr b w
  ext i : 1
  simpa [Basis.equivFun_symm_apply] using e (Pi.single i (1:ℝ))

def FramePath (γ : ℝ → L) (a b : ℝ) (u v : Raw L) :=
  ∃ F : ℝ → Raw L, F a = u ∧ F b = v ∧ ∀ w : Fin L.dim → ℝ,
    ContinuousOn (fun t => (⟨γ t,(F t).equivFun.symm w⟩ : TangentBundle L.model L)) (Icc a b)

theorem FramePath.join {γ : ℝ → L} {a b c : ℝ} {u v w : Raw L}
    (ab : a ≤ b) (bc : b ≤ c) (f : FramePath γ a b u v) (g : FramePath γ b c v w) :
    FramePath γ a c u w := by
  obtain ⟨F,fa,fb,hf⟩ := f
  obtain ⟨G,gb,gc,hg⟩ := g
  refine ⟨fun t => if t ≤ b then F t else G t,by simpa [ab],?_,?_⟩
  · rcases bc.eq_or_lt with rfl|l
    · simp [fb,← gc,gb]
    · simpa [not_le.mpr l]
  intro z
  have h : ∀ t ∈ Icc a c ∩ frontier (Iic b),
      (⟨γ t,(F t).equivFun.symm z⟩ : TangentBundle L.model L) =
      (⟨γ t,(G t).equivFun.symm z⟩ : TangentBundle L.model L) := by
    rw [frontier_Iic]
    rintro t ⟨_,ht⟩
    rw [mem_singleton_iff.mp ht,fb,gb]
  apply (ContinuousOn.piecewise (t := Iic b) h
    ((hf z).mono (by rw [isClosed_Iic.closure_eq]; exact fun _ h => ⟨h.1.1,h.2⟩))
    ((hg z).mono (by rw [compl_Iic,closure_Ioi]; exact fun _ h => ⟨h.2,h.1.2⟩))).congr
  intro t _
  simp only [Set.piecewise,mem_Iic]
  split <;> rfl

theorem frame_in_chart (φ : Param L (Ambient L)) (e : Raw L)
    (B : ∀ y : L, Frame L y)
    (eq : ∀ w (hw : w ∈ φ.source), B (φ w) = paramFrame φ e w hw)
    {γ : ℝ → L} {S : Set ℝ} (cg : ContinuousOn γ S) (inside : MapsTo γ S φ.target)
    {v : ℝ → Fin L.dim → ℝ} (cv : ContinuousOn v S) :
    ContinuousOn (fun t => (⟨γ t,(B (γ t)).equivFun.symm (v t)⟩ : TangentBundle L.model L)) S := by
  let f := φ.symm ∘ γ
  let w := fun t => e.equivFun.symm (v t)
  have cf : ContinuousOn f S := φ.symm.contMDiffOn_toFun.continuousOn.comp cg inside
  have cw : ContinuousOn w S := e.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn cv
  let g := fun t => (⟨f t,w t⟩ : TangentBundle 𝓘(ℝ,Ambient L) (Ambient L))
  have c : ContinuousOn g S :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Ambient L)).symm.continuous.comp_continuousOn
      (cf.prodMk cw)
  have h : ContinuousOn (tangentMap 𝓘(ℝ,Ambient L) L.model φ ∘ g) S := by
    intro t ht
    have ds := φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds (φ.map_target (inside ht)))
    exact (ds.continuousAt_tangentMap (x₀ := g t) (by simp)).comp_continuousWithinAt (c t ht)
  apply h.congr
  intro t ht
  have m : f t ∈ φ.source := φ.map_target (inside ht)
  have r : φ (f t) = γ t := φ.right_inv (inside ht)
  have id := congrArg (fun y => (⟨y,(B y).equivFun.symm (v t)⟩ : TangentBundle L.model L)) r
  rw [eq (f t) m,paramFrame,Basis.map_equivFun] at id
  exact id.symm

theorem relative_sign (o : Orientation L) {x y : L} (a c : Frame L x) (b d : Frame L y)
    (ab : o.sign x a = o.sign y b) (cd : o.sign x c = o.sign y d) :
    Real.sign (a.toMatrix c).det = Real.sign (b.toMatrix d).det := by
  have ha : (a.toMatrix c).det ≠ 0 := (a.isUnit_det c).ne_zero
  have hb : (b.toMatrix d).det ≠ 0 := (b.isUnit_det d).ne_zero
  have nn : o.sign y b ≠ 0 := by
    intro h
    have := o.unit y b; simp [h] at this
  rw [o.change _ a c,o.change _ b d,ab] at cd
  have e := mul_right_cancel₀ nn cd
  rcases ha.lt_or_gt with h|h
  · rw [Real.sign_of_neg h]
    rw [ite_eq_right h.not_gt] at e
    rcases hb.lt_or_gt with k|k
    · exact (Real.sign_of_neg k).symm
    · rw [ite_eq_left k] at e; norm_num at e
  · rw [Real.sign_of_pos h]
    rw [ite_eq_left h] at e
    rcases hb.lt_or_gt with k|k
    · rw [ite_eq_right k.not_gt] at e; norm_num at e
    · exact (Real.sign_of_pos k).symm

theorem FramePath.short [Nontrivial (Fin L.dim)] (o : Orientation L)
    {γ : ℝ → L} {a b : ℝ} (lt : a < b) (cg : ContinuousOn γ (Icc a b))
    (φ : Param L (Ambient L)) (inside : MapsTo γ (Icc a b) φ.target)
    (u v : Raw L) (sign : o.sign (γ a) u = o.sign (γ b) v) :
    FramePath γ a b u v := by
  let e : Raw L := Pi.basisFun ℝ _
  obtain ⟨B,h,eq⟩ := paramFrame_smooth φ e (φ.map_target (inside (left_mem_Icc.mpr lt.le)))
  let f := fun t => o.sign (γ t) (B (γ t))
  have cf : ContinuousOn f (Icc a b) := (o.continuous _ φ.open_target B h).comp cg inside
  have sab : f a = f b := by
    have hs (t) : f t = 1 ∨ f t = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit _ _)
    have nn (t) (ht : f t = 0) : False := by
      rcases hs t with h|h <;> linarith
    rcases hs a with l|l <;> rcases hs b with r|r
    · exact l.trans r.symm
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' lt.le cf
        (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨by linarith,by linarith⟩)
      exact (nn t ht).elim
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc lt.le cf
        (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨by linarith,by linarith⟩)
      exact (nn t ht).elim
    · exact l.trans r.symm
  obtain ⟨P,cp,det,l,r⟩ := JointTopology.DFrameBoundary.connect _ _
    ((B (γ a)).isUnit_det u).ne_zero (relative_sign o (B (γ a)) u (B (γ b)) v sab sign)
  let s := fun t => (t-a)/(b-a)
  have sl : s a = 0 := by simp [s]
  have sr : s b = 1 := div_self (sub_pos.mpr lt).ne'
  have cs : Continuous s := by unfold s; fun_prop
  refine ⟨fun t => act (L := L) (B (γ t)) (P (s t)) (det _),
    act_spec _ _ _ _ (by rw [sl]; exact l.eq_of_nhds),
    act_spec _ _ _ _ (by rw [sr]; exact r.eq_of_nhds),?_⟩
  intro w
  have cw : Continuous (fun t => (P (s t)).mulVec w) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ (fun j _ => ((cp i j).continuous.comp cs).mul continuous_const)
  exact (frame_in_chart φ e B eq cg inside cw.continuousOn).congr (by
    intro t _
    simp only [act_eval]; rfl)

theorem sign_frame [Nontrivial (Fin L.dim)] (o : Orientation L) (u : Raw L) (x y : L) :
    ∃ v : Raw L, o.sign x u = o.sign y v := by
  classical
  by_cases e : o.sign x u = o.sign y u
  · exact ⟨u,e⟩
  let i : Fin L.dim := Classical.arbitrary _
  let w : Fin L.dim → ℝˣ := fun j => if j = i then -1 else 1
  have h : (u.toMatrix (u.unitsSMul w)).det = -1 := by
    rw [Basis.toMatrix_unitsSMul,Matrix.det_diagonal,Finset.prod_eq_single i]
    · simp [w]
    · intro j _ ne; simp [w,ne]
    · simp
  refine ⟨u.unitsSMul w,?_⟩
  erw [o.change _ u (u.unitsSMul w),h,ite_eq_right (by norm_num : ¬ (0:ℝ) < -1)]
  have eq := (o.unit x u).trans (o.unit y u).symm
  simpa using (abs_eq_abs.mp eq).resolve_left e

theorem transport [Nontrivial (Fin L.dim)] (o : Orientation L)
    {γ : ℝ → L} {a b : ℝ} (lt : a < b) (cg : ContinuousOn γ (Icc a b))
    (inside : MapsTo γ (Icc a b) (L.model.interior L))
    (u v : Raw L) (sign : o.sign (γ a) u = o.sign (γ b) v) :
    FramePath γ a b u v := by
  have ex (t : Icc a b) : ∃ φ : Param L (Ambient L), γ t ∈ φ.target := by
    obtain ⟨e,h,_⟩ := ambient_chart (inside t.property)
    exact ⟨e.symm,h⟩
  choose φ hφ using ex
  let c := fun i => (Icc a b).domRestrict γ ⁻¹' (φ i).target
  have oc (i) : IsOpen (c i) := (φ i).open_target.preimage
    (continuousOn_iff_continuous_domRestrict.mp cg)
  obtain ⟨t,ta,inc,⟨m,tm⟩,cov⟩ := exists_monotone_Icc_subset_open_cover_Icc lt.le oc
    (fun z _ => mem_iUnion.mpr ⟨z,hφ z⟩)
  have run (n : ℕ) : ∃ w : Raw L, FramePath γ a (t n) u w ∧
      o.sign (γ a) u = o.sign (γ (t n)) w ∧ ((t n).val = b → w = v) := by
    induction n with
    | zero =>
      rw [ta]
      exact ⟨u,⟨fun _ => u,rfl,rfl,fun _ => by rw [Icc_self]; exact continuousOn_singleton _ _⟩,
        rfl,fun h => False.elim (lt.ne h)⟩
    | succ n ih =>
      obtain ⟨w,p,sw,last⟩ := ih
      obtain ⟨i,h⟩ := cov n
      have le : (t n).val ≤ (t (n+1)).val := inc (Nat.le_succ _)
      rcases le.eq_or_lt with eq|l
      · rw [← eq]; exact ⟨w,p,sw,last⟩
      have choose_next : ∃ z : Raw L, o.sign (γ a) u = o.sign (γ (t (n+1))) z ∧
          ((t (n+1)).val = b → z = v) := by
        by_cases e : (t (n+1)).val = b
        · rw [e]; exact ⟨v,sign,fun _ => rfl⟩
        obtain ⟨z,s⟩ := sign_frame o u (γ a) (γ (t (n+1)))
        exact ⟨z,s,fun k => (e k).elim⟩
      obtain ⟨z,sz,ez⟩ := choose_next
      have sub : Icc (t n).val (t (n+1)).val ⊆ Icc a b :=
        Icc_subset_Icc (t n).property.1 (t (n+1)).property.2
      have next := FramePath.short o l (cg.mono sub) (φ i)
        (fun s hs => h (show (⟨s,sub hs⟩ : Icc a b) ∈ Icc (t n) (t (n+1)) from ⟨hs.1,hs.2⟩))
        w z (sw.symm.trans sz)
      exact ⟨z,p.join (t n).property.1 l.le next,sz,ez⟩
  obtain ⟨w,p,_,e⟩ := run m
  rwa [e (tm m le_rfl),tm m le_rfl] at p
end IndexGeometry.TOP08.Belt

open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
open Module

abbrev Order (A : Sphere L q) (B : Sphere L r) :=
  Fin A.domain.dim ⊕ Fin B.domain.dim ≃ Fin L.dim

def asMap (a : AxisBasis A) (b : AxisBasis B) (e : Order A B) (c : Raw L) :=
  ((a.prod b).reindex e).equivFun.trans c.equivFun.symm

theorem asMap_col (a : AxisBasis A) (b : AxisBasis B) (e : Order A B) (c : Raw L) (i) :
    asMap a b e c ((a.prod b) i) = c (e i) := by
  let d := (a.prod b).reindex e
  have eq : d (e i) = (a.prod b) i := by simp [d]
  rw [← eq]
  change c.equivFun.symm (d.equivFun (d (e i))) = _
  apply c.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j; rw [Basis.equivFun_self,Basis.equivFun_self]

def longitudinal (q : ℕ) (t : ℝ) : Strip q →ₗ[ℝ] Strip q :=
  ((-t) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap LinearMap.id

theorem endpoint_map (p : PairStrips A B x y bad)
    (a a' : AxisBasis A) (b : AxisBasis B) (e : Order A B) (c : Raw L)
    (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1)
    (eq : ∀ i, a' i = longitudinal _ t (a i))
    (l : ∀ i, HEq (c (e (.inl i))) (mfderiv A.domain.model L.model A.incl
      (p.first.φ (t,0)) (paramFrame p.first.φ a' (t,0) (p.first.line t ht) i)))
    (rr : ∀ i, HEq (c (e (.inr i))) (mfderiv B.domain.model L.model B.incl
      (p.second.φ (t,0)) (paramFrame p.second.φ b (t,0) (p.second.line t ht) i))) :
    (∀ v : Strip (q-1), asMap a b e c (v,0) =
      (mfderiv 𝓘(ℝ,Strip (q-1)) L.model p.first.sheet.f (t,0) (-t*v.1,v.2) : Ambient L)) ∧
    ∀ w : Strip (r-1), HEq (asMap a b e c (0,w))
      (mfderiv 𝓘(ℝ,Strip (r-1)) L.model p.second.sheet.f (t,0) w) := by
  let f : Strip (q-1) →ₗ[ℝ] Ambient L :=
    (mfderiv 𝓘(ℝ,Strip (q-1)) L.model p.first.sheet.f (t,0)).toLinearMap
  let g : Strip (r-1) →ₗ[ℝ] Ambient L :=
    (mfderiv 𝓘(ℝ,Strip (r-1)) L.model p.second.sheet.f (t,0)).toLinearMap
  have h : (asMap a b e c).toLinearMap.comp (LinearMap.inl ℝ _ _) =
      f.comp (longitudinal _ t) := by
    apply a.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← eq i]
    have col := asMap_col a b e c (.inl i)
    rw [Basis.prod_apply] at col
    exact col.trans ((eq_of_heq (l i)).trans
      (strip_column p.first a' (p.first.line t ht) i))
  have k : (asMap a b e c).toLinearMap.comp (LinearMap.inr ℝ _ _) = g := by
    apply b.ext
    intro i
    have col := asMap_col a b e c (.inr i)
    rw [Basis.prod_apply] at col
    exact col.trans ((eq_of_heq (rr i)).trans
      (strip_column p.second b (p.second.line t ht) i))
  exact ⟨fun v => DFunLike.congr_fun h v,fun w => heq_of_eq (DFunLike.congr_fun k w)⟩

theorem opposite (p : PairStrips A B x y bad) (o : Orientation L) (s : ℝ)
    (hq : 2 ≤ q) (hr : 3 ≤ r) (dim : L.dim = q+r)
    (hx : Crossing o A B x s) (hy : Crossing o A B y (-s)) :
    Opposite p.first.sheet p.second.sheet := by
  have : Nontrivial (Fin L.dim) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a⟩ := axes A hq
  obtain ⟨b⟩ := axes B (by omega)
  let e : Order A B := finSumFinEquiv.trans (finCongr (by rw [A.dim,B.dim,dim]))
  have el (i) : (e (.inl i)).val = i.val := rfl
  have er (j) : (e (.inr j)).val = A.domain.dim + j.val := rfl
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  obtain ⟨u,lu,ru,su⟩ := hx.frames p.first.left p.second.left
    (paramFrame p.first.φ a _ (p.first.line _ hm))
    (paramFrame p.second.φ b _ (p.second.line _ hm)) e el er
  obtain ⟨v,lv,rv,sv⟩ := hy.frames p.first.right p.second.right
    (paramFrame p.first.φ (a.map (reflectAxis _)) _ (p.first.line _ hp))
    (paramFrame p.second.φ b _ (p.second.line _ hp)) e el er
  have sign : o.sign x u = o.sign y v := by
    rw [reflect_sign p.first,← strip_sign p.first a,← strip_sign p.second b] at sv
    have nn {M : Manifold} (O : Orientation M) {z} (c : Frame M z) : O.sign z c ≠ 0 := by
      intro n; have := O.unit z c; simp [n] at this
    rw [mul_neg,neg_mul,neg_inj] at sv
    exact mul_right_cancel₀ (nn A.orient _) (mul_right_cancel₀ (nn B.orient _) (su.symm.trans sv))
  let γ := fun t => p.first.sheet.f (t,0)
  have cg : ContinuousOn γ (Icc (-1:ℝ) 1) :=
    p.first.sheet.embedded.1.continuousOn.comp (by fun_prop) (fun t ht => p.first.line t ht)
  have inside : MapsTo γ (Icc (-1:ℝ) 1) (L.model.interior L) :=
    fun t ht => A.inside (p.first.sub ⟨_,p.first.line t ht,rfl⟩)
  have sign' : o.sign (γ (-1)) (u : Raw L) = o.sign (γ 1) (v : Raw L) := by
    have l : γ (-1) = x := p.first.left
    have r : γ 1 = y := p.first.right
    exact (congrArg (fun z => o.sign z (u : Raw L)) l).trans (sign.trans
      (congrArg (fun z => o.sign z (v : Raw L)) r).symm)
  obtain ⟨F,l,r,h⟩ := transport o (by norm_num : (-1:ℝ) < 1) cg inside u v sign'
  refine ⟨fun t => (asMap a b e (F t)).toLinearMap,fun t _ => (asMap a b e (F t)).bijective,
    fun w => h (((a.prod b).reindex e).equivFun w),?_⟩
  intro t ht
  rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl
  · dsimp only; erw [l]
    exact endpoint_map p a a b e u (-1) hm (fun i => by simp [longitudinal]) lu ru
  · dsimp only; erw [r]
    exact endpoint_map p a (a.map (reflectAxis _)) b e v 1 hp
      (fun i => by simp [reflectAxis,longitudinal]) lv rv
end IndexGeometry.TOP08.Belt

namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
/-- Local thickening along the two arcs suffices for cancellation. -/
theorem cancellation_of_rim_germs
    (thicken : ∀ {M L : Manifold} {W : Type} [TopologicalSpace W] {q r k : ℕ}
      (P : Passage M L W q r) (i : Fin r) (A : Sphere L q) (others : Fin k → Sphere L q)
      {x y : L} (p : PairStrips A (P.belts i) x y (forbidden P i others)),
      2 ≤ q → q + 3 ≤ L.dim → x ≠ y →
      (∀ h ∈ ({-1,1} : Set ℝ), ∃ C, Models p.first.sheet p.second.sheet h C) →
      Nonempty (RimGerms p))
    : cancellation := by
  intro M L _ W _ q r P hn hq hd hi o A k others dis ot tr i x y s ne hx hy label
  obtain ⟨p⟩ := select_strips P hq hd others dis ot tr i ne hx hy
  obtain ⟨g⟩ := thicken P i A others p hq hd ne
    (p.corner hq (by omega) (by omega) (tr i))
  obtain ⟨d⟩ := g.shrink (forbidden_closed P i others)
  obtain ⟨b⟩ := d.band
  obtain ⟨f⟩ := b.fill hn hq hd hi label
  exact f.remove hn hq hd (tr i) (opposite p o s hq (by omega) (by omega) hx hy)
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
abbrev Slab (p : ℕ) := Plane × Block p
def seat (g : ℝ → ℝ) (a : Strip q) : Slab q := (arc g a.1,a.2)
def axis (g : ℝ → ℝ) (t : ℝ) : Slab q := seat g (t,0)
def foot (p : Slab q) : Strip q := (p.1.1,p.2)
def dropTo (g : ℝ → ℝ) (p : Slab q) := seat g (foot p)
def gap (g : ℝ → ℝ) (p : Slab q) := p.1.2 - g p.1.1
def up (q : ℕ) : Slab q := ((0,1),0)

variable {g : ℝ → ℝ}

structure ExtendsAt (u : Branch A x y bad) (g : ℝ → ℝ)
    (H : Slab (q-1) → L) (t : ℝ) : Prop where
  source : (t,0) ∈ u.φ.source
  fixed : ∀ᶠ z in 𝓝 ((t,0) : Strip (q-1)), H (seat g z) = u.sheet.f z
  smooth : ∀ᶠ z in 𝓝 (axis g t), ContMDiffAt 𝓘(ℝ,Slab (q-1)) L.model ∞ H z
  inj : Function.Injective (mfderiv 𝓘(ℝ,Slab (q-1)) L.model H (axis g t))

variable {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}

theorem ExtendsAt.congr (a : ExtendsAt u g H t) (cg : ContDiff ℝ ∞ g)
    (e : J =ᶠ[𝓝 (axis g t)] H) : ExtendsAt u g J t := by
  have c : Continuous (seat (q := q-1) g) := by unfold seat arc; fun_prop
  refine ⟨a.source,?_,?_,?_⟩
  · filter_upwards [a.fixed,(c.continuousAt (x := (t,0))).eventually e] with z hz h
    exact h.trans hz
  · filter_upwards [a.smooth,e.eventuallyEq_nhds] with z hz h
    exact hz.congr_of_eventuallyEq h
  · rw [e.mfderiv_eq]
    exact a.inj

section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → L} {z : E}

theorem chart_smooth (e : LocalCoord L) (he : F z ∈ e.source)
    (h : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) L.model ∞ F w) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (e ∘ F) w := by
  filter_upwards [h,h.self_of_nhds.continuousAt (e.open_source.mem_nhds he)] with w hw ew
  exact contMDiffAt_iff_contDiffAt.mp ((e.contMDiffOn.contMDiffAt
    (e.open_source.mem_nhds ew)).comp w hw)

theorem chart_inj (e : LocalCoord L) (he : F z ∈ e.source)
    (d : ContMDiffAt 𝓘(ℝ,E) L.model ∞ F z)
    (h : Function.Injective (mfderiv 𝓘(ℝ,E) L.model F z)) :
    Function.Injective (fderiv ℝ (e ∘ F) z) := by
  have a := mfderiv_comp z (g := (e : L → Ambient L)) (f := F)
    (e.mdifferentiableAt (by simp) he) (d.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at a
  intro l r eq
  apply h
  apply ((e.isLocalDiffeomorphAt _ _ _ he).mfderivToContinuousLinearEquiv (by simp)).injective
  exact (DFunLike.congr_fun a l).symm.trans (eq.trans (DFunLike.congr_fun a r))

theorem chart_back (e : LocalCoord L) {f : E → Ambient L} (he : f z ∈ e.target)
    (d : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (h : Function.Injective (fderiv ℝ f z)) :
    (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) L.model ∞ (e.symm ∘ f) w) ∧
    Function.Injective (mfderiv 𝓘(ℝ,E) L.model (e.symm ∘ f) z) := by
  constructor
  · filter_upwards [d,d.self_of_nhds.continuousAt (e.open_target.mem_nhds he)] with w hw ew
    exact (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds ew)).comp w
      (contMDiffAt_iff_contDiffAt.mpr hw)
  · rw [mfderiv_comp z (e.symm.mdifferentiableAt (by simp) he)
      ((contMDiffAt_iff_contDiffAt.mpr d.self_of_nhds).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact ((e.symm.isLocalDiffeomorphAt _ _ _ he).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp h
end Local

theorem ExtendsAt.inside (a : ExtendsAt u g H t) :
    H (axis g t) ∈ L.model.interior L := by
  rw [axis,a.fixed.self_of_nhds]
  exact A.inside (u.sub ⟨_,a.source,rfl⟩)

theorem ExtendsAt.near (a : ExtendsAt u g H t) (cg : ContDiff ℝ ∞ g) :
    ∀ᶠ s in 𝓝 t, ExtendsAt u g H s := by
  obtain ⟨e,he,_⟩ := ambient_chart a.inside
  have c : Continuous (axis (q := q-1) g) := by unfold axis seat arc; fun_prop
  have l : Continuous (fun s : ℝ => (s,(0 : Block (q-1)))) := continuous_id.prodMk continuous_const
  have d := chart_smooth e he a.smooth
  have k := chart_inj e he a.smooth.self_of_nhds a.inj
  have i : ∀ᶠ z in 𝓝 (axis g t), Function.Injective (fderiv ℝ (e ∘ H) z) :=
    (d.self_of_nhds.continuousAt_fderiv (by simp)) (ContinuousLinearMap.isOpen_injective.mem_nhds k)
  have p := a.smooth.self_of_nhds.continuousAt (e.open_source.mem_nhds he)
  filter_upwards [l.continuousAt (u.φ.open_source.mem_nhds a.source),
    (l.continuousAt (x := t)).eventually a.fixed.eventually_nhds,
    c.continuousAt.eventually a.smooth.eventually_nhds,c.continuousAt.eventually i,
    c.continuousAt p] with s hs eq sm inj inE
  refine ⟨hs,eq,sm,?_⟩
  have b := mfderiv_comp (axis g s) (g := (e : L → Ambient L)) (f := H)
    (e.mdifferentiableAt (by simp) inE) (sm.self_of_nhds.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at b
  intro l r eq
  apply inj
  exact (DFunLike.congr_fun b l).trans ((congrArg (diffAt e _) eq).trans
    (DFunLike.congr_fun b r).symm)
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}

theorem outside_two {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E < Module.finrank ℝ F) (a b : E →L[ℝ] F) :
    ∃ v, v ∉ a.toLinearMap.range ∧ v ∉ b.toLinearMap.range := by
  have ex (f : E →L[ℝ] F) : ∃ v, v ∉ f.toLinearMap.range := by
    by_contra! h
    exact dim.not_ge (LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) h)
  obtain ⟨x,hx⟩ := ex a
  obtain ⟨y,hy⟩ := ex b
  by_cases h : x ∈ b.toLinearMap.range
  · by_cases k : y ∈ a.toLinearMap.range
    · refine ⟨x+y,fun n => hx ?_,fun n => hy ?_⟩
      · simpa using a.toLinearMap.range.sub_mem n k
      · simpa using b.toLinearMap.range.sub_mem n h
    · exact ⟨y,k,hy⟩
  · exact ⟨x,hx,h⟩

theorem out_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E →L[ℝ] F} {v : F}
    (h : v ∉ f.toLinearMap.range) {a : ℝ} (e : a • v ∈ f.toLinearMap.range) : a = 0 := by
  by_contra n
  exact h (by simpa [inv_smul_smul₀ n] using f.toLinearMap.range.smul_mem a⁻¹ e)

def rise {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Strip q → F) (g : ℝ → ℝ) (v : F) (z : Slab q) := f (foot z) + gap g z • v

theorem rise_seat {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Strip q → F) (g : ℝ → ℝ) (v : F) (z) : rise f g v (seat g z) = f z := by
  simp [rise,seat,foot,gap,arc]

theorem rise_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Strip q → F} (cg : ContDiff ℝ ∞ g) (v : F) {p : Slab q}
    (h : ContDiffAt ℝ ∞ f (foot p)) :
    ContDiffAt ℝ ∞ (rise f g v) p ∧
    ∀ w, fderiv ℝ (rise f g v) p w = fderiv ℝ f (foot p) (foot w) +
      (w.1.2 - deriv g p.1.1 * w.1.1) • v := by
  have d : ContDiff ℝ ∞ (foot (q := q)) := by unfold foot; fun_prop
  have s : ContDiff ℝ ∞ (gap (q := q) g) := by unfold gap; fun_prop
  refine ⟨(h.comp p d.contDiffAt).add (s.contDiffAt.smul contDiffAt_const),?_⟩
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane (Block q))
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane (Block q))
  let l := x.prod (ContinuousLinearMap.snd ℝ Plane (Block q))
  have dg := ((cg.differentiable (by simp)) (x p)).hasDerivAt
  have du := (y.hasFDerivAt (x := p)).sub (dg.comp_hasFDerivAt p x.hasFDerivAt)
  have df := (h.differentiableAt (by simp)).hasFDerivAt.comp p (f := ⇑l) l.hasFDerivAt
  have k := df.add (du.smul_const v)
  intro w
  exact (DFunLike.congr_fun k.fderiv w).trans (by
    simp [x,y,l,foot,smul_eq_mul,mul_comm])

theorem simple_extension (cg : ContDiff ℝ ∞ g) (dim : q+2 ≤ L.dim)
    (ht : (t,0) ∈ u.φ.source) : ∃ H, ExtendsAt u g H t := by
  obtain ⟨e,he,_⟩ := ambient_chart (A.inside (u.sub ⟨_,ht,rfl⟩))
  let f := e ∘ u.sheet.f
  have h := (branch_tangent e u ht he).1
  have d : Module.finrank ℝ (Strip (q-1)) < Module.finrank ℝ (Ambient L) := by
    simp [Strip,Block,Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod]; omega
  let a := fderiv ℝ f (t,0)
  obtain ⟨v,n,_⟩ := outside_two d a a
  let R := rise f g v
  have eq (z : Strip (q-1)) : R (seat g z) = f z := rise_seat _ _ _ _
  have re : R (axis g t) ∈ e.target := (eq (t,0)).symm ▸ e.map_source he
  have dr : ∀ᶠ z in 𝓝 (axis g t), ContDiffAt ℝ ∞ R z := by
    have c : Continuous (foot (q := q-1)) := by unfold foot; fun_prop
    filter_upwards [(c.continuousAt (x := axis g t)).eventually h] with z hz
    exact (rise_diff cg v hz).1
  have ir : Function.Injective (fderiv ℝ R (axis g t)) := by
    have i : Function.Injective a := chart_inj e he
      (u.sheet.embedded.1.contMDiffAt (u.φ.open_source.mem_nhds ht)) (by
        have d := u.sheet.embedded.2.2 _ ht
        rw [mfderivWithin_of_mem_nhds (u.sheet.opened.mem_nhds ht)] at d
        exact d)
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    rw [(rise_diff (p := axis g t) (f := f) cg v h.self_of_nhds).2] at hw
    have zero := out_zero n (a := w.1.2 - deriv g t * w.1.1)
      (show _ ∈ a.toLinearMap.range from ⟨-foot w,by
        change a (-foot w) = _
        rw [map_neg]; exact (neg_eq_of_add_eq_zero_right hw)⟩)
    change a (foot w) + (w.1.2 - deriv g t * w.1.1) • v = 0 at hw
    rw [zero,zero_smul,add_zero] at hw
    have ew := i (hw.trans (map_zero a).symm)
    have x : w.1.1 = 0 := congrArg Prod.fst ew
    have y : w.2 = 0 := congrArg Prod.snd ew
    rw [x,mul_zero,sub_zero] at zero
    exact Prod.ext (Prod.ext x zero) y
  obtain ⟨sm,inj⟩ := chart_back e re dr ir
  refine ⟨e.symm ∘ R,ht,?_,sm,inj⟩
  have c := u.sheet.embedded.1.continuousOn.continuousAt (u.φ.open_source.mem_nhds ht)
  filter_upwards [c (e.open_source.mem_nhds he)] with z hz
  rw [Function.comp_apply,eq]
  exact e.left_inv hz
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}

def interpolate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f j : E → F) (b : E → ℝ) (z : E) :=
  f z + b z • (j z - f z)

def pencil {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f j : E → F) (z : E) (r : ℝ) :=
  fderiv ℝ f z + r • (fderiv ℝ j z - fderiv ℝ f z)

section Mix
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f j : E → F} {z : E}

theorem interpolate_deriv (df : ContDiffAt ℝ ∞ f z) (dj : ContDiffAt ℝ ∞ j z)
    {b : E → ℝ} (db : ContDiff ℝ ∞ b) (eq : f z = j z) :
    fderiv ℝ (interpolate f j b) z = pencil f j z (b z) := by
  have a := (df.differentiableAt (by simp)).hasFDerivAt
  have h := (dj.differentiableAt (by simp)).hasFDerivAt
  have k := a.add (((db.differentiable (by simp)) z).hasFDerivAt.smul (h.sub a))
  have e := k.fderiv
  simp [eq] at e
  exact e

theorem pencil_open [FiniteDimensional ℝ E] (df : ContDiffAt ℝ ∞ f z)
    (dj : ContDiffAt ℝ ∞ j z)
    (inj : ∀ r : ℝ, Function.Injective (pencil f j z r)) :
    ∀ᶠ w in 𝓝 z, ∀ r ∈ Icc (0:ℝ) 1, Function.Injective (pencil f j w r) := by
  let U := {p : E × ℝ | Function.Injective (pencil f j p.1 p.2)}
  have sub : ({z} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ interior U := by
    rintro ⟨w,r⟩ ⟨h,_⟩
    obtain rfl := mem_singleton_iff.mp h
    have a := (df.continuousAt_fderiv (by simp)).comp (f := @Prod.fst E ℝ)
      (x := (w,r)) continuousAt_fst
    have b := (dj.continuousAt_fderiv (by simp)).comp (f := @Prod.fst E ℝ)
      (x := (w,r)) continuousAt_fst
    exact mem_interior_iff_mem_nhds.mpr ((a.add (continuousAt_snd.smul (b.sub a)))
      (ContinuousLinearMap.isOpen_injective.mem_nhds (inj r)))
  obtain ⟨X,Y,o,_,h,k,m⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  filter_upwards [o.mem_nhds (h (mem_singleton _))] with w hw
  exact fun r hr => interior_subset (m (show (w,r) ∈ X ×ˢ Y from ⟨hw,k hr⟩))

theorem pencil_rise {f : Slab q → F} {z : Slab q} (cg : ContDiff ℝ ∞ g)
    (df : ContDiffAt ℝ ∞ f z) (inj : Function.Injective (fderiv ℝ f z))
    (h : gap g z = 0) {v : F} (nv : v ∉ (fderiv ℝ f z).toLinearMap.range) (r : ℝ) :
    Function.Injective (pencil f (rise (f ∘ seat g) g v) z r) := by
  let d := gap (q := q) g
  let P := fun w => w - d w • up q
  have dz : P z = z := by simp [P,d,h]
  have dd : ContDiff ℝ ∞ d := by unfold d gap; fun_prop
  have dh := ((dd.differentiable (by simp)) z).hasFDerivAt
  have dp := (hasFDerivAt_id (𝕜 := ℝ) z).sub (dh.smul_const (up q))
  have k := ((show HasFDerivAt f (fderiv ℝ f z) (P z) from
    dz.symm ▸ (df.differentiableAt (by simp)).hasFDerivAt).comp z (f := P) dp).add (dh.smul_const v)
  have eq : rise (f ∘ seat g) g v = f ∘ P + (fun w => d w • v) := by
    funext w
    have ew : seat g (foot w) = P w := by
      ext <;> simp [P,d,seat,arc,foot,gap,up]
    simp only [rise,Pi.add_apply,Function.comp_apply,ew,d]
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let a := fderiv ℝ f z
  let s := fderiv ℝ d z w
  unfold pencil at hw
  rw [eq,k.fderiv] at hw
  change a w + r • ((a (w - s • up q) + s • v) - a w) = 0 at hw
  rw [map_sub,map_smul] at hw
  have m : a (w - (r*s) • up q) + (r*s) • v = 0 := by
    rw [map_sub,map_smul]
    convert hw using 1
    module
  have zero := out_zero nv (a := r*s) (show _ ∈ a.toLinearMap.range from
    ⟨-(w - (r*s) • up q),by change a _ = _; rw [map_neg]; exact neg_eq_of_add_eq_zero_right m⟩)
  rw [zero,zero_smul,zero_smul,sub_zero,add_zero] at m
  exact inj (m.trans (map_zero a).symm)
end Mix
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000

theorem ExtendsAt.turn (a : ExtendsAt u g H t) (cg : ContDiff ℝ ∞ g)
    (e : LocalCoord L) (he : H (axis g t) ∈ e.source) (v : Ambient L)
    (nv : v ∉ (fderiv ℝ (e ∘ H) (axis g t)).toLinearMap.range)
    {O : Set ℝ} (ho : O ∈ 𝓝 t) :
    ∃ K : Slab (q-1) → L, (∀ s, ExtendsAt u g H s → ExtendsAt u g K s) ∧
      K =ᶠ[𝓝 (axis g t)] e.symm ∘ rise (e ∘ u.sheet.f) g v ∧
      ∀ s ∉ O, K =ᶠ[𝓝 (axis g s)] H := by
  classical
  let f := e ∘ H
  let j := rise (f ∘ seat g) g v
  let z : Slab (q-1) := axis g t
  have cf := chart_smooth e he a.smooth
  have cs : ContDiff ℝ ∞ (seat (q := q-1) g) := by unfold seat arc; fun_prop
  have ca : Continuous (axis (q := q-1) g) := by unfold axis seat arc; fun_prop
  have cj : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ j w := by
    have c : Continuous (dropTo (q := q-1) g) := by unfold dropTo foot; fun_prop
    have dz : dropTo g z = z := rfl
    have n : ∀ᶠ w in 𝓝 (dropTo g z), ContDiffAt ℝ ∞ f w := cf
    filter_upwards [(c.continuousAt (x := z)).eventually n] with w hw
    exact (rise_diff cg v (hw.comp (foot w) (f := seat g) cs.contDiffAt)).1
  have ci : ∀ᶠ w in 𝓝 z, ∀ r ∈ Icc (0:ℝ) 1, Function.Injective (pencil f j w r) :=
    pencil_open cf.self_of_nhds cj.self_of_nhds
      (pencil_rise cg cf.self_of_nhds (chart_inj e he a.smooth.self_of_nhds a.inj)
        (by simp [gap,axis,seat,arc]) nv)
  have ne : ∀ᶠ s in 𝓝 t, H (axis g s) ∈ e.source :=
    (a.smooth.self_of_nhds.continuousAt.comp ca.continuousAt) (e.open_source.mem_nhds he)
  have good := (eventually_mem_set.mpr ho).and (ne.and
    (ca.continuousAt.eventually (ci.and cj.eventually_nhds)))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp good
  let b : ContDiffBump t := ⟨r/4,r/2,by linarith,by linarith⟩
  let d : Slab (q-1) → ℝ := fun p => b p.1.1
  have cd : ContDiff ℝ ∞ d := b.contDiff.comp (contDiff_fst.comp contDiff_fst)
  let m := interpolate f j d
  let K := fun p => if H p ∈ e.source then e.symm (m p) else H p
  have keep (s) (hs : s ∉ Metric.ball t r) : K =ᶠ[𝓝 (axis g s)] H := by
    have l : b.rOut < dist s t := lt_of_lt_of_le (show r/2 < r by linarith)
      (not_lt.mp (show ¬ dist s t < r from hs))
    have c : Continuous (fun p : Slab (q-1) => dist p.1.1 t) := by fun_prop
    filter_upwards [(c.continuousAt (x := axis g s)) (lt_mem_nhds l)] with p hp
    unfold K
    split
    · rename_i h
      have zero : d p = 0 := b.zero_of_le_dist (le_of_lt hp)
      simp only [m,interpolate,zero,zero_smul,add_zero]
      exact e.left_inv h
    · rfl
  refine ⟨K,?_,?_,fun s hs => keep s (fun h => hs (sub h).1)⟩
  · intro s hs
    by_cases k : s ∈ Metric.ball t r
    · obtain ⟨_,hs',inj,dj⟩ := sub k
      have df := chart_smooth e hs' hs.smooth
      have dm : ∀ᶠ w in 𝓝 (axis g s), ContDiffAt ℝ ∞ m w := by
        filter_upwards [df,dj] with w fw jw
        exact fw.add (cd.contDiffAt.smul (jw.sub fw))
      have fixed (w : Strip (q-1)) : m (seat g w) = f (seat g w) := by
        have eq : j (seat g w) = f (seat g w) := rise_seat _ _ _ _
        simp [m,interpolate,eq]
      have im : Function.Injective (fderiv ℝ m (axis g s)) := by
        unfold m
        rw [interpolate_deriv df.self_of_nhds dj.self_of_nhds cd (rise_seat (f ∘ seat g) g v (s,0)).symm]
        exact inj _ ⟨b.nonneg,b.le_one⟩
      have target : m (axis g s) ∈ e.target := by
        rw [axis,fixed]; exact e.map_source hs'
      obtain ⟨sm,ii⟩ := chart_back e target dm im
      have E : K =ᶠ[𝓝 (axis g s)] e.symm ∘ m := by
        filter_upwards [hs.smooth.self_of_nhds.continuousAt (e.open_source.mem_nhds hs')] with p hp
        exact ite_eq_left (show H p ∈ e.source from hp)
      refine ExtendsAt.congr ⟨hs.source,?_,sm,ii⟩ cg E
      filter_upwards [hs.fixed,(hs.smooth.self_of_nhds.continuousAt.comp (f := seat (q := q-1) g)
        (cs.continuous.continuousAt (x := (s,0)))) (e.open_source.mem_nhds hs')] with w hw h
      rw [Function.comp_apply,fixed]
      exact (e.left_inv (show H (seat g w) ∈ e.source from h)).trans hw
    · exact hs.congr cg (keep s k)
  · have proj : Continuous (fun p : Slab (q-1) => p.1.1) := by fun_prop
    have ft : Continuous (foot (q := q-1)) := by unfold foot; fun_prop
    filter_upwards [a.smooth.self_of_nhds.continuousAt (e.open_source.mem_nhds he),
      (proj.continuousAt (x := z)).eventually b.eventuallyEq_one,
      (ft.continuousAt (x := z)).eventually a.fixed] with w hw h1 h2
    have one : d w = 1 := h1
    have eq : m w = j w := by simp [m,interpolate,one]
    unfold K
    rw [ite_eq_left (show H w ∈ e.source from hw),eq]
    simp only [Function.comp_apply,j,rise,f,h2]
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}

theorem splice (cg : ContDiff ℝ ∞ g) (dim : q+2 ≤ L.dim) (hq : 2 ≤ q)
    {a b : ℝ} (at' : a < t) (tb : t < b)
    (h : ∀ s ∈ Icc a t, ExtendsAt u g H s)
    (j : ∀ s ∈ Icc t b, ExtendsAt u g J s) :
    ∃ K, (∀ s ∈ Icc a b, ExtendsAt u g K s) ∧
      K =ᶠ[𝓝 (axis g a)] H ∧ K =ᶠ[𝓝 (axis g b)] J := by
  have ht := h t ⟨at'.le,le_rfl⟩
  have jt := j t ⟨le_rfl,tb.le⟩
  obtain ⟨e,he,_⟩ := ambient_chart ht.inside
  have je : J (axis g t) ∈ e.source := by
    rw [axis,jt.fixed.self_of_nhds,← ht.fixed.self_of_nhds]; exact he
  have d : Module.finrank ℝ (Slab (q-1)) < Module.finrank ℝ (Ambient L) := by
    simp [Slab,Plane,Block,Ambient,SmoothManifolds.ModelData.Euclidean,Module.finrank_prod]
    omega
  obtain ⟨v,hv,jv⟩ := outside_two d (fderiv ℝ (e ∘ H) (axis g t))
    (fderiv ℝ (e ∘ J) (axis g t))
  obtain ⟨F,hf,f0,fa⟩ := ht.turn cg e he v hv (Ioo_mem_nhds at' tb)
  obtain ⟨G,hg,g0,gb⟩ := jt.turn cg e je v jv (Ioo_mem_nhds at' tb)
  let K := fun p : Slab (q-1) => if p.1.1 ≤ t then F p else G p
  have c : Continuous (fun p : Slab (q-1) => p.1.1) := by fun_prop
  have l (s : ℝ) (hs : s < t) : K =ᶠ[𝓝 (axis g s)] F := by
    filter_upwards [(c.continuousAt (x := axis g s)) (gt_mem_nhds hs)] with p hp
    exact ite_eq_left (le_of_lt hp)
  have r (s : ℝ) (hs : t < s) : K =ᶠ[𝓝 (axis g s)] G := by
    filter_upwards [(c.continuousAt (x := axis g s)) (lt_mem_nhds hs)] with p hp
    exact ite_eq_right (not_le.mpr hp)
  refine ⟨K,?_,(l a at').trans (fa _ (fun k => lt_irrefl _ k.1)),
    (r b tb).trans (gb _ (fun k => lt_irrefl _ k.2))⟩
  intro s hs
  rcases lt_trichotomy s t with m|rfl|m
  · exact (hf s (h s ⟨hs.1,m.le⟩)).congr cg (l _ m)
  · apply (hf s ht).congr cg
    filter_upwards [g0.trans f0.symm] with p hp
    unfold K; split <;> simp [hp]
  · exact (hg s (j s ⟨m.le,hs.2⟩)).congr cg (r _ m)

theorem across (cg : ContDiff ℝ ∞ g) (dim : q+2 ≤ L.dim) (hq : 2 ≤ q)
    (l : ExtendsAt u g H (-1)) (r : ExtendsAt u g J 1) :
    ∃ K, (∀ s ∈ Icc (-1:ℝ) 1, ExtendsAt u g K s) ∧
      K =ᶠ[𝓝 (axis g (-1))] H ∧ K =ᶠ[𝓝 (axis g 1)] J := by
  let S := Icc (-1:ℝ) 1
  have ex (z : S) : ∃ F, ExtendsAt u g F z.val := simple_extension cg dim (u.line _ z.property)
  choose F hF using ex
  let U := fun i : S => {z : S | ExtendsAt u g (F i) z.val}
  have op (i) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact continuousAt_subtype_val ((show ExtendsAt u g (F i) z.val from hz).near cg)
  obtain ⟨s,s0,mon,⟨m,sm⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (by norm_num : (-1:ℝ) ≤ 1) op (fun z _ => mem_iUnion.mpr ⟨z,hF z⟩)
  have run (n : ℕ) : ∃ K, (∀ t ∈ Icc (-1:ℝ) (s n).val, ExtendsAt u g K t) ∧
      K =ᶠ[𝓝 (axis g (-1))] H := by
    induction n with
    | zero =>
      rw [s0,Icc_self]
      exact ⟨H,fun _ h => (mem_singleton_iff.mp h).symm ▸ l,EventuallyEq.rfl⟩
    | succ n ih =>
      obtain ⟨K,k,k0⟩ := ih
      obtain ⟨i,hi⟩ := cover n
      have le : (s n).val ≤ (s (n+1)).val := mon (Nat.le_succ _)
      rcases le.eq_or_lt with eq|lt
      · rw [← eq]; exact ⟨K,k,k0⟩
      obtain ⟨δ,dp,hδ⟩ := Metric.mem_nhds_iff.mp ((k _ ⟨(s n).property.1,le_rfl⟩).near cg)
      obtain ⟨t,lo,up⟩ := exists_between (lt_min lt (lt_add_of_pos_right _ dp))
      obtain ⟨tb,dt⟩ := lt_min_iff.mp up
      have sub : ∀ w ∈ Icc (-1:ℝ) t, ExtendsAt u g K w := by
        intro w hw
        rcases le_total w (s n).val with e|e
        · exact k _ ⟨hw.1,e⟩
        · apply hδ; rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e)]
          linarith [hw.2]
      have fr : ∀ w ∈ Icc t (s (n+1)).val, ExtendsAt u g (F i) w := by
        intro w hw
        have h : w ∈ S := ⟨(s n).property.1.trans (lo.le.trans hw.1),
          hw.2.trans (s (n+1)).property.2⟩
        exact hi (show (⟨w,h⟩ : S) ∈ Icc (s n) (s (n+1)) from ⟨lo.le.trans hw.1,hw.2⟩)
      obtain ⟨G,hg,eg,_⟩ := splice cg dim hq ((s n).property.1.trans_lt lo) tb sub fr
      exact ⟨G,hg,eg.trans k0⟩
  obtain ⟨K,k,eq⟩ := run m
  rw [sm m le_rfl] at k
  obtain ⟨δ,dp,hδ⟩ := Metric.mem_nhds_iff.mp (r.near cg)
  obtain ⟨t,lo,up⟩ := exists_between (max_lt (by norm_num : (-1:ℝ) < 1)
    (sub_lt_self _ dp))
  obtain ⟨a,b⟩ := max_lt_iff.mp lo
  obtain ⟨G,hg,g0,g1⟩ := splice cg dim hq a up
    (fun w hw => k w ⟨hw.1,hw.2.trans up.le⟩)
    (show ∀ w ∈ Icc t 1, ExtendsAt u g J w from by
      intro w hw
      apply hδ; rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hw.1,hw.2])
  exact ⟨G,hg,g0.trans eq,g1⟩
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1700000

theorem immersion_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → L} {z : E}
    (i : F z ∈ L.model.interior L)
    (sm : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) L.model ∞ F w)
    (inj : Function.Injective (mfderiv 𝓘(ℝ,E) L.model F z)) :
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ ContMDiffOn 𝓘(ℝ,E) L.model ∞ F U ∧ InjOn F U ∧
      ∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ,E) L.model F w) := by
  obtain ⟨e,he,_⟩ := ambient_chart i
  have df := chart_smooth e he sm
  have k := chart_inj e he sm.self_of_nhds inj
  let d := fderiv ℝ (e ∘ F) z
  obtain ⟨b,hb⟩ := d.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr k)
  let B := b.toContinuousLinearMap
  have h : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (B ∘ e ∘ F) z := by
    apply localDiffeomorph_between_spaces (i := ContinuousLinearEquiv.refl ℝ E)
    · filter_upwards [df] with w hw
      exact B.contDiff.contDiffAt.comp w hw
    · have u := B.hasFDerivAt.comp z (df.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      convert u using 1
      ext v
      exact (DFunLike.congr_fun hb v).symm
  obtain ⟨φ,hφ,eq⟩ := h
  obtain ⟨U,sub,ou,hz⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (φ.open_source.mem_nhds hφ) (inter_mem sm
      (sm.self_of_nhds.continuousAt (e.open_source.mem_nhds he))))
  refine ⟨U,ou,hz,fun _ h => (sub h).2.1.contMDiffWithinAt,?_,?_⟩
  · intro p hp r hr er
    exact φ.toOpenPartialHomeomorph.injOn (sub hp).1 (sub hr).1
      ((eq (sub hp).1).symm.trans ((congrArg (B ∘ e) er).trans (eq (sub hr).1)))
  intro w hw
  have localφ := φ.isLocalDiffeomorphAt _ _ _ (sub hw).1
  have ev : B ∘ e ∘ F =ᶠ[𝓝 w] φ :=
    eventually_of_mem (φ.open_source.mem_nhds (sub hw).1) (fun _ h => eq h)
  have ev' := ev.symm.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  have hB := (contMDiff_iff_contDiff.mpr (B.contDiff (n := ∞))).contMDiffAt
    (x := e (F w))
  have dc := hB.comp (F w) (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (sub hw).2.2))
  intro v v' heq
  apply (localφ.mfderivToContinuousLinearEquiv (by simp)).injective
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ w v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ w v'
  rw [ev',← Function.comp_assoc,mfderiv_comp w (dc.mdifferentiableAt (by simp))
    ((sub hw).2.1.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg _ (congrArg (mfderiv L.model 𝓘(ℝ,E) (B ∘ e) (F w)) heq)

def middle (q : ℕ) := ContinuousLinearMap.inl ℝ Plane (Block q)

theorem ExtendsAt.contact (a : ExtendsAt u g H t) (cg : ContDiff ℝ ∞ g)
    {D : Plane → L} (d : D =ᶠ[𝓝 (arc g t)] H ∘ middle (q-1)) :
    ∀ᶠ z in 𝓝 (arc g t), D z ∈ range A.incl → arc g z.1 = z := by
  obtain ⟨U,o,h,_,i,_⟩ := immersion_near a.inside a.smooth a.inj
  have c : Continuous (seat (q := q-1) g) := by unfold seat arc; fun_prop
  have p : Continuous (foot (q := q-1)) := by unfold foot; fun_prop
  have k := sheet_germ (A := u.sheet) c p (fun _ => rfl) a.source
    a.smooth.self_of_nhds.continuousAt ⟨U,o.mem_nhds h,i⟩ a.fixed
  have n : H (axis g t) ∉ range A.incl \ u.sheet.points := by
    rw [axis,a.fixed.self_of_nhds]
    exact fun h => h.2 ⟨_,a.source,rfl⟩
  have m := a.smooth.self_of_nhds.continuousAt
    ((chartSheet_remote A u.φ u.line).isOpen_compl.mem_nhds n)
  have cm := (middle (q-1)).continuous.continuousAt (x := arc g t)
  filter_upwards [d,cm.eventually k,cm m] with z hz he hn
  intro hit
  rw [hz,Function.comp_apply] at hit
  have mem : H (middle (q-1) z) ∈ u.sheet.points :=
    Classical.byContradiction fun nh => hn ⟨hit,nh⟩
  exact congrArg Prod.fst (he.mp mem)

theorem axis_deriv {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D : V → L} {F : E → L} {z : V}
    (e : V → E) (l : V →L[ℝ] E) (he : HasFDerivAt e l z)
    (df : ContMDiffAt 𝓘(ℝ,E) L.model ∞ F (e z)) (eq : D =ᶠ[𝓝 z] F ∘ e) (v : V) :
    (mfderiv 𝓘(ℝ,V) L.model D z v : Ambient L) =
      (mfderiv 𝓘(ℝ,E) L.model F (e z) (l v) : Ambient L) := by
  rw [eq.mfderiv_eq,mfderiv_comp z (df.mdifferentiableAt (by simp))
    he.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,he.fderiv]
  rfl

theorem ExtendsAt.patch (a : ExtendsAt u g H t)
    {D : Plane → L} (d : D =ᶠ[𝓝 (arc g t)] H ∘ middle (q-1)) :
    ∃ U : Set Plane, IsOpen U ∧ arc g t ∈ U ∧
      ContMDiffOn 𝓘(ℝ,Plane) L.model ∞ D U ∧ InjOn D U ∧
      ∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ,Plane) L.model D w) := by
  apply immersion_near
  · rw [d.eq_of_nhds]; exact a.inside
  · have c := (middle (q-1)).continuous.continuousAt (x := arc g t)
    filter_upwards [c.eventually a.smooth,d.eventuallyEq_nhds] with w hw he
    exact (hw.comp w (contMDiffAt_iff_contDiffAt.mpr
      (middle (q-1)).contDiff.contDiffAt)).congr_of_eventuallyEq he
  · intro w v e
    have he := axis_deriv _ _ (middle (q-1)).hasFDerivAt a.smooth.self_of_nhds d
    exact congrArg Prod.fst (a.inj ((he w).symm.trans (e.trans (he v))))

theorem ExtendsAt.independent (a : ExtendsAt u g H t)
    {D : Plane → L} (d : D =ᶠ[𝓝 (arc g t)] H ∘ middle (q-1)) (hl : arc g t ∈ lens)
    (v : Plane) (w : Block (q-1))
    (eq : HEq (mfderivWithin 𝓘(ℝ,Plane) L.model D lens (arc g t) v)
      (mfderiv 𝓘(ℝ,Strip (q-1)) L.model u.sheet.f (t,0) (0,w))) : w = 0 := by
  obtain ⟨U,o,h,sm,_⟩ := a.patch d
  rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (lens_unique _ hl))
    ((sm.contMDiffAt (o.mem_nhds h)).mdifferentiableAt (by simp))] at eq
  let b := fun z : Block (q-1) => (t,z)
  let c := fun z : Block (q-1) => (arc g t,z)
  have eb : u.sheet.f ∘ b =ᶠ[𝓝 0] H ∘ c := by
    have cb : Continuous b := continuous_const.prodMk continuous_id
    filter_upwards [(cb.continuousAt (x := 0)).eventually a.fixed] with z hz
    exact hz.symm
  have db : HasFDerivAt b (ContinuousLinearMap.inr ℝ ℝ _) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have dc : HasFDerivAt c (ContinuousLinearMap.inr ℝ Plane _) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have x1 := axis_deriv _ _ (middle (q-1)).hasFDerivAt a.smooth.self_of_nhds d v
  have x2 := axis_deriv b _ db (u.sheet.embedded.1.contMDiffAt
    (u.sheet.opened.mem_nhds a.source)) (D := u.sheet.f ∘ b) EventuallyEq.rfl w
  have x3 := axis_deriv c _ dc a.smooth.self_of_nhds eb w
  exact (congrArg Prod.snd (a.inj (x1.symm.trans ((eq_of_heq eq).trans
    (x2.symm.trans x3))))).symm
end IndexGeometry.TOP08.Belt


open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Belt
open PositionSpec Whitney
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {L : Manifold} {q r : ℕ} {A : Sphere L q} {B : Sphere L r}
variable {x y : L} {bad : Set L}
variable {g : ℝ → ℝ} {u : Branch A x y bad} {H J : Slab (q-1) → L} {t : ℝ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

theorem along_of_extension (cg : ContDiff ℝ ∞ g)
    (sub : ∀ s ∈ Icc (-1:ℝ) 1, arc g s ∈ lens)
    (h : ∀ s ∈ Icc (-1:ℝ) 1, ExtendsAt u g H s)
    {D : Plane → L} (e : ∀ s ∈ Icc (-1:ℝ) 1, D =ᶠ[𝓝 (arc g s)] H ∘ middle (q-1)) :
    ∃ C, Along u D C g := by
  let C := {z | z ∈ lens ∧ (D z ∈ range A.incl → arc g z.1 = z)}
  refine ⟨C,fun t ht => ⟨sub t ht,inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((h t ht).contact cg (e t ht)))⟩,?_,?_⟩
  · intro z hz hit
    have lo : z.1^2-1 ≤ z.2 := hz.1.1
    have hi : z.2 ≤ 0 := hz.1.2
    exact ⟨z.1,by constructor <;> nlinarith,hz.2 hit⟩
  intro t ht
  exact ⟨(e t ht).eq_of_nhds.trans (h t ht).fixed.self_of_nhds,
    (h t ht).independent (e t ht) (sub t ht)⟩

def slabLeft (p q : ℕ) : Slab p →L[ℝ] Box p q :=
  (ContinuousLinearMap.id ℝ Plane).prodMap (ContinuousLinearMap.inl ℝ (Block p) (Block q))

def slabRight (p q : ℕ) : Slab q →L[ℝ] Box p q :=
  (ContinuousLinearMap.id ℝ Plane).prodMap (ContinuousLinearMap.inr ℝ (Block p) (Block q))

theorem restrict_corner {m n : ℕ} (C : Corner L m n) (j : Slab (q-1) →L[ℝ] Box m n)
    (ij : Function.Injective j) (ht : (t,0) ∈ u.φ.source)
    (hj : j (axis g t) ∈ C.source)
    (eq : ∀ᶠ z in 𝓝 ((t,0) : Strip (q-1)), C (j (seat g z)) = u.sheet.f z) :
    ExtendsAt u g (C ∘ j) t := by
  refine ⟨ht,eq,?_,?_⟩
  · filter_upwards [(j.continuous.continuousAt (x := axis g t)) (C.open_source.mem_nhds hj)] with z hz
    exact (C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hz)).comp z
      (contMDiffAt_iff_contDiffAt.mpr j.contDiff.contDiffAt)
  · rw [mfderiv_comp _ (C.mdifferentiableAt (by simp) hj)
      (j.differentiableAt.mdifferentiableAt),mfderiv_eq_fderiv,j.fderiv]
    exact ((C.isLocalDiffeomorphAt _ _ _ hj).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp ij

theorem corners {p : PairStrips A B x y bad} {C : Corner L (q-1) (r-1)}
    (ht : t ∈ ({-1,1} : Set ℝ)) (c : Models p.first.sheet p.second.sheet t C) :
    ExtendsAt p.first 0 (C ∘ slabLeft (q-1) (r-1)) t ∧
    ExtendsAt p.second height (C ∘ slabRight (q-1) (r-1)) t := by
  have ti : t ∈ Icc (-1:ℝ) 1 := by
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num
  have e : arc height t = arc 0 t := by
    rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num [arc,height]
  constructor
  · refine restrict_corner C _ ?_ (p.first.line _ ti) c.1 c.2.1
    exact fun _ _ h => Prod.ext (congrArg (fun z : Box (q-1) (r-1) => z.1) h) (congrArg (Prod.fst ∘ Prod.snd) h)
  · refine restrict_corner C _ ?_ (p.second.line _ ti) ?_ c.2.2
    · exact fun _ _ h => Prod.ext (congrArg (fun z : Box (q-1) (r-1) => z.1) h) (congrArg (Prod.snd ∘ Prod.snd) h)
    · change (arc height t,0,0) ∈ C.source
      rw [e]; exact c.1

theorem rim_glue (p : PairStrips A B x y bad)
    {F : Slab (q-1) → L} {G : Slab (r-1) → L}
    (f : ∀ t ∈ Icc (-1:ℝ) 1, ExtendsAt p.first 0 F t)
    (k : ∀ t ∈ Icc (-1:ℝ) 1, ExtendsAt p.second height G t)
    (agree : ∀ t ∈ ({-1,1} : Set ℝ),
      F ∘ middle (q-1) =ᶠ[𝓝 (arc 0 t)] G ∘ middle (r-1)) :
    Nonempty (RimGerms p) := by
  let a := F ∘ middle (q-1)
  let b := G ∘ middle (r-1)
  let D := fun z : Plane => if height z.1 / 2 < z.2 then a z else b z
  have atEnd (t) (ht : t ∈ ({-1,1} : Set ℝ)) :
      D =ᶠ[𝓝 (arc 0 t)] a ∧ D =ᶠ[𝓝 (arc height t)] b := by
    have e : arc height t = arc 0 t := by
      rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl <;> norm_num [arc,height]
    rw [e]
    have top : D =ᶠ[𝓝 (arc 0 t)] a := by
      filter_upwards [agree t ht] with z hz
      change a z = b z at hz
      unfold D; split <;> simp [hz]
    exact ⟨top,top.trans (agree t ht)⟩
  have c : Continuous (fun z : Plane => height z.1 / 2) := by unfold height; fun_prop
  have both (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      D =ᶠ[𝓝 (arc 0 t)] a ∧ D =ᶠ[𝓝 (arc height t)] b := by
    by_cases e : t ∈ ({-1,1} : Set ℝ)
    · exact atEnd t e
    have ht' : height t < 0 := by
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at e
      unfold height
      nlinarith [lt_of_le_of_ne ht.1 (Ne.symm e.1),lt_of_le_of_ne ht.2 e.2]
    constructor
    · filter_upwards [(isOpen_lt c continuous_snd).mem_nhds
        (show height (arc 0 t).1 / 2 < (arc 0 t).2 by change height t / 2 < 0; linarith)] with z hz
      exact ite_eq_left (show height z.1 / 2 < z.2 from hz)
    · filter_upwards [(isOpen_lt continuous_snd c).mem_nhds
        (show (arc height t).2 < height (arc height t).1 / 2 by change height t < height t / 2; linarith)]
        with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt (show z.2 < height z.1 / 2 from hz)))
  refine ⟨⟨D,along_of_extension contDiff_const (fun s hs => (in_lens s hs).1) f
    (fun t ht => (both t ht).1),along_of_extension (by unfold height; fun_prop)
    (fun s hs => (in_lens s hs).2) k (fun t ht => (both t ht).2),?_⟩⟩
  rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact (f t ht).patch (both t ht).1
  · exact (k t ht).patch (both t ht).2

theorem thicken_strips (p : PairStrips A B x y bad)
    (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : L.dim = q+r)
    (c : ∀ t ∈ ({-1,1} : Set ℝ), ∃ C, Models p.first.sheet p.second.sheet t C) :
    Nonempty (RimGerms p) := by
  obtain ⟨X,hx⟩ := c (-1) (.inl rfl)
  obtain ⟨Y,hy⟩ := c 1 (.inr rfl)
  obtain ⟨l,rx⟩ := corners (p := p) (.inl rfl) hx
  obtain ⟨l',r'⟩ := corners (p := p) (.inr rfl) hy
  obtain ⟨F,hf,fx,fy⟩ := across contDiff_const (by omega) hq l l'
  obtain ⟨G,hg,gx,gy⟩ := across (by unfold height; fun_prop) (by omega) hr rx r'
  apply rim_glue p hf hg
  intro t ht
  have left (s : ℝ) := (middle (q-1)).continuous.continuousAt (x := arc 0 s)
  have right (s : ℝ) := (middle (r-1)).continuous.continuousAt (x := arc 0 s)
  rcases (show t = -1 ∨ t = 1 from ht) with rfl|rfl
  · rw [show axis (q := r-1) height (-1) = middle (r-1) (arc 0 (-1)) by
      change (arc height (-1),0) = (arc 0 (-1),0); norm_num [arc,height]] at gx
    filter_upwards [(left _).eventually fx,(right _).eventually gx] with z h k
    exact h.trans k.symm
  · rw [show axis (q := r-1) height 1 = middle (r-1) (arc 0 1) by
      change (arc height 1,0) = (arc 0 1,0); norm_num [arc,height]] at gy
    filter_upwards [(left _).eventually fy,(right _).eventually gy] with z h k
    exact h.trans k.symm

theorem prove_cancellation : cancellation := by
  apply cancellation_of_rim_germs
  intro M L W _ q r k P i A others x y p hq hd _ c
  exact thicken_strips p hq (by omega) (by omega) c
end IndexGeometry.TOP08.Belt
