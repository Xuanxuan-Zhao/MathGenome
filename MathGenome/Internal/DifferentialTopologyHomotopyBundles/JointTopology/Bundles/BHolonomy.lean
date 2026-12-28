import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHolonomy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_10
import Mathlib.Topology.Subpath
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Holonomy
open SmoothManifolds FormData GaugeData Specs.Geo0702.Core.Principal P202Specs.Topology
universe u
variable {n d : ℕ} {M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {C : SmoothPrincipalBundle S L H Q}
open scoped unitInterval
open ConnectionCharts
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
set_option maxHeartbeats 800000

private theorem subdivide (U : M → Set M) (hu : ∀ z, IsOpen (U z)) (hz : ∀ z, z ∈ U z)
    (R : ∀ {x y : M}, PathClass x y → Prop)
    (hr : ∀ x, R (.refl x))
    (ht : ∀ {x y z : M} (a : PathClass x y) (b : PathClass y z),
      R a → R b → R (a.trans b))
    (hl : ∀ {x y : M} (a : Path x y) (z : M), (∀ t, a t ∈ U z) → R (.mk a))
    {x y : M} (a : PathClass x y) : R a := by
  obtain ⟨a⟩ := a
  obtain ⟨t,h0,hm,⟨N,hN⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun z => a ⁻¹' U z)
      (fun z => (hu z).preimage a.continuous)
      (fun r _ => Set.mem_iUnion.mpr ⟨a r,hz _⟩)
  have step (k : ℕ) : R (.mk (a.subpath (t 0) (t k))) := by
    induction k with
    | zero => rw [Path.subpath_self]; exact hr _
    | succ k ih =>
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath a (t 0) (t k) (t (k+1))]
      apply ht _ _ ih
      obtain ⟨z,hz'⟩ := hs k
      apply hl _ z
      intro r
      have he : a.subpath (t k) (t (k+1)) r ∈ Set.range (a.subpath (t k) (t (k+1))) := ⟨r,rfl⟩
      rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ k))] at he
      obtain ⟨s,hs',es⟩ := he
      exact es ▸ show a s ∈ U z from hz' hs'
  have last := step N
  rw [h0,hN N le_rfl,Path.subpath_zero_one] at last
  have uncast {v w : M} (hv : v = x) (hw : w = y) :
      R (.mk (a.cast hv hw)) → R (.mk a) := by subst v; subst w; exact id
  exact uncast _ _ last

variable {ω : Connection B} {η : Connection C} {x y : M}

private theorem natural (T : Transport ω) (V : Transport η) (h : IsFlat B ω)
    (f : P → Q) (ha : ∀ p g, f (B.action.act p g) = C.action.act (f p) g)
    (hf : ∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
      localForm B ω s = 0 → ∃ t : LocalSection C U hu,
        localForm C η t = 0 ∧ ∀ z, t.toFun z = f (s.toFun z))
    (a : PathClass x y) (p : Mark B x) (q : Mark C x) (e : f p.val = q.val) :
    f (T.move a p).val = (V.move a q).val := by
  have through := ((FlatLocal.result.{u,u} B).1 ω).1.mp h
  have cover (z : M) : ∃ (U : Set M) (hu : IsOpen U), z ∈ U ∧
      ∃ s : LocalSection B U hu, localForm B ω s = 0 := by
    obtain ⟨r,er⟩ := GaugeData.frame B z
    obtain ⟨U,hu,hr,s,_,hs⟩ := through r
    exact ⟨U,hu,er ▸ hr,s,hs⟩
  choose U hu hz s hs using cover
  let R {i j : M} (b : PathClass i j) := ∀ (r : Mark B i) (w : Mark C i),
    f r.val = w.val → f (T.move b r).val = (V.move b w).val
  suffices R a from this p q e
  refine subdivide U hu hz (@R) ?_ ?_ ?_ a
  · intro i r w er
    rw [T.refl,V.refl]; exact er
  · intro i j k b c hb hc r w er
    rw [T.trans,V.trans]
    exact hc _ _ (hb r w er)
  · intro i j b z hb r w er
    obtain ⟨t,ht,et⟩ := hf (s z) (hs z)
    obtain ⟨g,eg,_⟩ := API.uniqueAction B.toPrincipalBundle
      ((s z).toFun ⟨b 0,hb 0⟩) r.val
      (((s z).projects _).trans (b.source.trans r.property.symm))
    rw [T.chart (s z) (hs z) b hb r g eg.symm,ha,V.chart t ht b hb w g,et]
    rw [et,← ha,eg,er]

private theorem cancelAct (p : P) {g k : G}
    (e : B.action.act p g = B.action.act p k) : g = k :=
  (API.uniqueAction B.toPrincipalBundle p _ (B.proj_act p k).symm).unique e rfl

private theorem compareMoves (h : IsFlat B ω) (T V : Transport ω)
    (a : PathClass x y) (p : Mark B x) :
    (T.move a p).val = (V.move a p).val :=
  natural T V h id (fun _ _ => rfl) (fun s hs => ⟨s,hs,fun _ => rfl⟩) a p p rfl

private theorem build (T : Transport ω) (p : Mark B x) : ∃ ρ, Represents ω p ρ := by
  have aux (γ : Pi1 M x) : ∃ g, B.action.act p.val g = (T.move (pathClass γ) p).val :=
    (API.uniqueAction B.toPrincipalBundle _ _
      (p.property.trans (T.move (pathClass γ) p).property.symm)).exists
  choose k hk using aux
  have one : k 1 = 1 := by
    apply cancelAct (B := B) p.val
    rw [hk,B.action.act_one]
    change (T.move (.refl x) p).val = p.val
    rw [T.refl]; rfl
  have mul (a b : Pi1 M x) : k (a*b) = k b * k a := by
    apply cancelAct (B := B) p.val
    rw [hk,← B.action.act_mul,hk]
    change (T.move ((pathClass a).trans (pathClass b)) p).val = _
    rw [T.trans]
    have ea : T.move (pathClass a) p =
        (⟨B.action.act p.val (k a),(B.proj_act _ _).trans p.property⟩ : Mark B x) :=
      Subtype.ext (hk a).symm
    rw [ea,T.equiv]
  let ρ : Pi1 M x →* G :=
    { toFun := fun a => (k a)⁻¹
      map_one' := by rw [one,inv_one]
      map_mul' := fun a b => by rw [mul,mul_inv_rev] }
  refine ⟨ρ,T,fun γ => ?_⟩
  change _ = B.action.act p.val (k γ)⁻¹⁻¹
  rw [inv_inv,hk]

theorem existence : existenceTypeFull.{u} := by
  intro n d M G P _ _ _ _ S L H B ω x p h
  obtain ⟨T,hr,ht,_,he,hc,_⟩ := FlatTransport.result B ω h
  obtain ⟨ρ,hρ⟩ := build (ω := ω) ⟨@T,hr,@ht,@he,@hc⟩ p
  refine ⟨ρ,hρ,?_⟩
  rintro τ ⟨V,hV⟩
  obtain ⟨W,hW⟩ := hρ
  apply MonoidHom.ext
  intro γ
  apply inv_injective
  apply cancelAct (B := B) p.val
  rw [← hV,← hW]
  exact compareMoves h V W _ p

theorem change : changeTypeFull.{u} := by
  intro n d M G P _ _ _ _ S L H B ω x p
  rintro h a r er ρ τ ⟨T,hT⟩ ⟨V,hV⟩ γ
  have ea : r = (⟨B.action.act p.val a,(B.proj_act _ _).trans p.property⟩ : Mark B x) :=
    Subtype.ext er
  apply inv_injective
  apply cancelAct (B := B) r.val
  rw [← hV,compareMoves h V T,ea,T.equiv,hT]
  simp [B.action.act_mul,mul_assoc]

private theorem isoSection (f : SmoothPrincipalIso B C)
    (h : IsFlatIso B C ω η f) {U : Set M} {hu : IsOpen U}
    (s : LocalSection B U hu) (hs : localForm B ω s = 0) :
    ∃ t : LocalSection C U hu, localForm C η t = 0 ∧
      ∀ z, t.toFun z = f.toHomeomorph (s.toFun z) := by
  let t : LocalSection C U hu :=
    ⟨fun z => f.toHomeomorph (s.toFun z),
      fun z => (f.over_base _).trans (s.projects z),smooth_comp s.smooth f.smooth_toFun⟩
  refine ⟨t,Eq.trans ?_ hs,fun _ => rfl⟩
  unfold localForm
  rw [← h.2.2]
  apply ev_ext (L := L)
  intro z v
  refine (ev_pull (L := L) t.smooth η.form z v).trans ?_
  symm
  refine (ev_pull (L := L) s.smooth _ z v).trans ?_
  refine (ev_pull (L := L) f.smooth_toFun η.form _ _).trans ?_
  exact congrArg (ev (L := L) η.form _) (chain s.smooth f.smooth_toFun z v)

theorem invariant : invariantTypeFull.{u} := by
  intro n d M G P Q _ _ _ _ _ S L H B C ω η x p q
  rintro f ⟨hf,ep⟩ ρ τ ⟨T,hT⟩ ⟨V,hV⟩
  apply MonoidHom.ext
  intro γ
  have e := natural T V hf.1 f.toHomeomorph f.equivariant
    (fun s hs => isoSection f hf s hs) (pathClass γ) p q ep
  rw [hT,hV,f.equivariant,ep] at e
  exact inv_injective (cancelAct (B := C) q.val e)

end JointTopology.Bundles.Holonomy
