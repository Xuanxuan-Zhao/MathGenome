import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualSharpCollars
import Mathlib.Topology.CompactOpen

noncomputable section
namespace JointTopology.RelativeTrace.Sharp
open HandleData SurgeryData SmoothManifolds Set Topology
universe u v
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}

section
variable {X : Type v} [TopologicalSpace X]

structure PiecePath (P : Plots X) where
  path : ℝ → X ≃ₜ X
  start : ∀ x, path 0 x = x
  cont : Continuous (fun p : ℝ × X => path p.1 p.2)
  back : Continuous (fun p : ℝ × X => (path p.1).symm p.2)
  plots : ∀ {m : ℕ} {s : Set (Euclidean m)} (p : s → X)
    (τ : s → ℝ) (x : s), ambient id s τ x →
      (P s p x ↔ P s (fun y => path (τ y) (p y)) x)

theorem piecePlots {P : Plots X} (h : PiecePath P) (i : X → M.X)
    (hi : ∀ x, matchesAt P (charts M.smooth) i x)
    (b : ℝ → M.X ≃ₜ M.X) (hb : ∀ t x, b t (i x) = i (h.path t x))
    {m : ℕ} {s : Set (Euclidean m)} (p : s → M.X) (hp : ∀ y, p y ∈ range i)
    (τ : s → ℝ) (x : s) (ht : ambient id s τ x) :
    charts M.smooth s p x ↔ charts M.smooth s (fun y => b (τ y) (p y)) x := by
  choose f hf using hp
  have e : p = i ∘ f := (funext hf).symm
  rw [e]
  simp only [Function.comp_apply, hb]
  exact (hi _ m s f x rfl).symm.trans ((h.plots f τ x ht).trans
    (hi _ m s (fun y => h.path (τ y) (f y)) x rfl))

theorem pieceRange (i : X → M.X) (h : X ≃ₜ X) (b : M.X ≃ₜ M.X)
    (hb : ∀ x, b (i x) = i (h x)) (y : M.X) : b y ∈ range i ↔ y ∈ range i := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := h.surjective x
    exact ⟨z,b.injective ((hb z).trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(hb x).symm⟩
end

abbrev keptPlots (a : Framing L k q) : Plots (complement a) :=
  fun s f t => charts L.smooth s (Subtype.val ∘ f) t

variable (R : Replacement a M)

theorem endCases {P : M.X → Prop} (hl : ∀ x, P (R.keep x)) (hr : ∀ x, P (R.insert x)) :
    ∀ y, P y := by
  intro y
  obtain ⟨x,rfl⟩ := R.quotientMap.surjective y
  cases x with
  | inl z => exact hl z
  | inr z => exact hr z

theorem descend (f : ℝ → complement a → complement a) (g : ℝ → Wall q k → Wall q k)
    (cf : Continuous (fun p : ℝ × complement a => f p.1 p.2))
    (cg : Continuous (fun p : ℝ × Wall q k => g p.1 p.2))
    (hm : ∀ t x y, R.keep x = R.insert y → R.keep (f t x) = R.insert (g t y)) :
    ∃ b : ℝ → M.X → M.X, Continuous (fun p : ℝ × M.X => b p.1 p.2) ∧
      (∀ t x, b t (R.keep x) = R.keep (f t x)) ∧
      (∀ t y, b t (R.insert y) = R.insert (g t y)) := by
  let F := Sum.elim R.keep R.insert
  let G := fun t => Sum.elim (R.keep ∘ f t) (R.insert ∘ g t)
  have compat (t : ℝ) (x y) (h : F x = F y) : G t x = G t y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => cases R.kept.injective (show R.keep x = R.keep y from h); rfl
      | inr y => exact hm t x y h
    | inr x =>
      cases y with
      | inl y => exact (hm t y x h.symm).symm
      | inr y => cases R.inserted.injective (show R.insert x = R.insert y from h); rfl
  choose j hj using (show Function.Surjective F from R.quotientMap.surjective)
  let b := fun t => G t ∘ j
  have eq (t : ℝ) (x) : b t (F x) = G t x := compat t _ _ (hj _)
  refine ⟨b,?_,fun t x => eq t (.inl x),fun t x => eq t (.inr x)⟩
  apply R.quotientMap.continuous_lift_prod_right
  change Continuous (fun p : ℝ × (complement a ⊕ Wall q k) => b p.1 (F p.2))
  simp only [eq]
  have c := ((R.kept.continuous.comp cf).sumElim
    (R.inserted.continuous.comp cg)).comp Homeomorph.prodSumDistrib.continuous
  apply c.congr
  rintro ⟨t,x|y⟩ <;> rfl

theorem glueMotion (f : PiecePath (keptPlots a)) (g : PiecePath (wallPlots q k))
    (hf : ∀ t (x : complement a) (z : Rim k q), x.val = a.a (rim z) → f.path t x = x)
    (hg : ∀ t (z : Rim k q), g.path t (rim z.swap) = rim z.swap) :
    ∃ b : Motion R, (∀ t x, b.path t (R.keep x) = R.keep (f.path t x)) ∧
      (∀ t y, b.path t (R.insert y) = R.insert (g.path t y)) := by
  obtain ⟨b,cb,bl,br⟩ := descend R (fun t => f.path t) (fun t => g.path t) f.cont g.cont
    (by
      intro t x y h
      obtain ⟨z,hz,rfl⟩ := (R.meet x y).mp h
      rwa [hf t x z hz, hg])
  obtain ⟨j,cj,jl,jr⟩ := descend R (fun t => (f.path t).symm) (fun t => (g.path t).symm)
    f.back g.back (by
      intro t x y h
      obtain ⟨z,hz,rfl⟩ := (R.meet x y).mp h
      rwa [(f.path t).symm_apply_eq.mpr (hf t x z hz).symm,
        (g.path t).symm_apply_eq.mpr (hg t z).symm])
  let B : ℝ → M.X ≃ₜ M.X := fun t => {
    toFun := b t
    invFun := j t
    left_inv := endCases R (P := fun y => j t (b t y) = y)
      (fun x => by simp only [bl,jl,Homeomorph.symm_apply_apply])
      (fun y => by simp only [br,jr,Homeomorph.symm_apply_apply])
    right_inv := endCases R (P := fun y => b t (j t y) = y)
      (fun x => by simp only [jl,bl,Homeomorph.apply_symm_apply])
      (fun y => by simp only [jr,br,Homeomorph.apply_symm_apply])
    continuous_toFun := cb.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cj.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨B,?_,cb,cj,fun t => pieceRange R.keep (f.path t) (B t) (bl t),
    fun t => pieceRange R.insert (g.path t) (B t) (br t),?_,?_⟩,bl,br⟩
  · exact endCases R (P := fun y => b 0 y = y)
      (fun x => by rw [bl,f.start]) (fun y => by rw [br,g.start])
  · intro t z
    exact (br t _).trans (congrArg R.insert (hg t z))
  · rintro S (rfl|rfl)
    · exact piecePlots f R.keep R.keepSmooth B bl
    · exact piecePlots g R.insert R.insertSmooth B br

section
variable {X Y : Type u} {U : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U]

structure Change (P : Plots X) (Q : Plots Y) where
  path : ℝ → X ≃ₜ Y
  cont : Continuous (fun p : ℝ × X => path p.1 p.2)
  back : Continuous (fun p : ℝ × Y => (path p.1).symm p.2)
  plots : ∀ {m : ℕ} {s : Set (Euclidean m)} (p : s → X)
    (τ : s → ℝ) (x : s), ambient id s τ x →
      (P s p x ↔ Q s (fun y => path (τ y) (p y)) x)

variable {P : Plots X} {Q : Plots Y}

theorem Change.smooth (c : Change P Q) (t : ℝ) (z : X) :
    matchesAt P Q (c.path t) z := by
  intro m s f x _
  exact c.plots f (fun _ => t) x
    ⟨univ,isOpen_univ,mem_univ _,fun _ => t,contDiffOn_const,Filter.EventuallyEq.rfl⟩

theorem Change.restrict (c : Change P Q) {i : U → X} {j : U → Y}
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (pres : ∀ t x, c.path t x ∈ range j ↔ x ∈ range i) :
    ∃ f : ℝ → U ≃ₜ U, Continuous (fun p : ℝ × U => f p.1 p.2) ∧
      Continuous (fun p : ℝ × U => (f p.1).symm p.2) ∧
      ∀ t x, c.path t (i x) = j (f t x) := by
  choose F hF using fun t x => (pres t (i x)).mpr (mem_range_self x)
  choose G hG using fun t y => (pres t ((c.path t).symm (j y))).mp
    (by rw [Homeomorph.apply_symm_apply]; exact mem_range_self _)
  have cf : Continuous (fun p : ℝ × U => F p.1 p.2) := by
    apply hj.continuous_iff.mpr
    exact (c.cont.comp (continuous_fst.prodMk (hi.continuous.comp continuous_snd))).congr
      (fun p => (hF p.1 p.2).symm)
  have cg : Continuous (fun p : ℝ × U => G p.1 p.2) := by
    apply hi.continuous_iff.mpr
    exact (c.back.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))).congr
      (fun p => (hG p.1 p.2).symm)
  let e : ℝ → U ≃ₜ U := fun t => {
    toFun := F t
    invFun := G t
    left_inv := fun x => hi.injective (by rw [hG,hF,Homeomorph.symm_apply_apply])
    right_inv := fun y => hj.injective (by rw [hF,hG,Homeomorph.apply_symm_apply])
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  exact ⟨e,cf,cg,fun t x => (hF t x).symm⟩

theorem Change.restrictPlots (c : Change P Q) (A : Plots U) {i : U → X} {j : U → Y}
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (si : ∀ z, matchesAt A P i z) (sj : ∀ z, matchesAt A Q j z)
    (pres : ∀ t x, c.path t x ∈ range j ↔ x ∈ range i)
    (start : ∀ x, c.path 0 (i x) = j x) :
    ∃ f : PiecePath A, ∀ t x, c.path t (i x) = j (f.path t x) := by
  obtain ⟨f,cf,cg,hf⟩ := c.restrict hi hj pres
  refine ⟨⟨f,fun x => hj.injective ((hf 0 x).symm.trans (start x)),cf,cg,?_⟩,hf⟩
  intro m s p τ x ht
  have h := (si _ m s p x rfl).trans (c.plots (i ∘ p) τ x ht)
  simp only [Function.comp_apply,hf] at h
  exact h.trans (sj _ m s (fun y => f (τ y) (p y)) x rfl).symm
end

variable {C D : Cobordism L M}

def keptTop (T : Trace a C) (x : complement a) := T.top.map x.val

theorem topEmbedding (T : Trace a C) : IsEmbedding T.top.map := by
  have h : T.top.map = fun x => T.parametrization (x,1) := funext T.level
  rw [h]
  exact T.product.1.1.isEmbedding.comp (isEmbedding_prodMkLeft (1 : unitInterval))

theorem keptTopPlots (T : Trace a C) (z : complement a) :
    matchesAt (keptPlots a) (charts T.cylinder.smooth) (keptTop T) z := by
  intro n s f x _
  let p := fun y => ((f y).val,(1 : unitInterval))
  have eq : keptTop T ∘ f = T.parametrization ∘ p := funext fun y => T.level _
  rw [eq, ← T.product.1.2 _ n s p x rfl]
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => (1 : ℝ),contDiffOn_const,
    Filter.EventuallyEq.rfl⟩,fun h => h.1⟩

theorem wallEmb : IsEmbedding (@wall k q) := by
  apply (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).of_comp_iff.mp
  exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem freeEmb : IsEmbedding (@free k q) :=
  (Homeomorph.prodComm _ _).isEmbedding.comp wallEmb

theorem freeRange (p : Handle k q) : p ∈ range free ↔ p ∈ freeFace k q := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.1.property
  · intro h
    exact ⟨(⟨p.2.val,h⟩,p.1),rfl⟩

theorem freePlots (z : Wall q k) :
    matchesAt (wallPlots q k) (handlePlots k q) free z := by
  intro n s f x _
  constructor <;> rintro ⟨U,o,h,g,dg,e⟩ <;>
    refine ⟨U,o,h,fun p => (g p).swap,dg.snd.prodMk dg.fst,?_⟩ <;>
    exact e.mono fun y hy => congrArg Prod.swap hy

theorem keptTopRange (T : Trace a C) (x : T.cylinder.X) :
    x ∈ range (keptTop T) ↔ x ∈ range T.top.map ∧
      ¬ ∃ z, wall z ∉ freeFace k q ∧ T.top.map (a.a z) = x := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨⟨y.val,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    exact y.property ⟨z,lt_of_le_of_ne z.2.property hz,(topEmbedding T).injective e⟩
  · rintro ⟨⟨y,rfl⟩,h⟩
    refine ⟨⟨y,?_⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact h ⟨z,ne_of_lt hz,rfl⟩

/-- Paths on the sharp summands. No action on the replacement is part of the data. -/
structure Transport (T : Trace a C) (Z : Trace a D) where
  c : Change (charts T.cylinder.smooth) (charts Z.cylinder.smooth)
  g : Change (handlePlots k q) (handlePlots k q)
  startTop : ∀ x, c.path 0 (T.top.map x) = Z.top.map x
  startBlock : ∀ x, g.path 0 x = x
  top : ∀ t x, c.path t x ∈ range Z.top.map ↔ x ∈ range T.top.map
  wallPres : ∀ t x, g.path t x ∈ range wall ↔ x ∈ range wall
  freePres : ∀ t x, g.path t x ∈ freeFace k q ↔ x ∈ freeFace k q
  common : ∀ t z y, g.path t (wall z) = wall y →
    c.path t (T.top.map (a.a z)) = Z.top.map (a.a y)
  fixed : ∀ t (z : Rim k q), g.path t (wall (rim z)) = wall (rim z)
  bottom : ∀ x, c.path 1 (T.parametrization (x,0)) = Z.parametrization (x,0)
  boundaryPres : ∀ x, x ∈ boundary T.cylinder.smooth ↔ c.path 1 x ∈ boundary Z.cylinder.smooth

structure Deformation (T : Trace a C) (Z : Trace a D) extends Transport T Z where
  r : ℝ
  pos : 0 < r
  left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    c.path 1 (T.step.glue.rounding.left (z,p)) = Z.step.glue.rounding.left (z,t)
  right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    g.path 1 (T.step.glue.rounding.right (z,p)) = Z.step.glue.rounding.right (z,t)

namespace Deformation
variable {T : Trace a C} {Z : Trace a D} (H : Deformation T Z)

theorem keptPres (t : ℝ) (x : T.cylinder.X) :
    H.c.path t x ∈ range (keptTop Z) ↔ x ∈ range (keptTop T) := by
  obtain ⟨w,_,_,hw⟩ := H.g.restrict wallEmb wallEmb H.wallPres
  rw [keptTopRange,keptTopRange,H.top]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,rfl⟩ := (w t).surjective y
    rw [← hw,H.freePres] at hy
    exact ⟨z,hy,(H.c.path t).injective ((H.common t z _ (hw t z)).trans he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨w t z,by rwa [← hw,H.freePres],(H.common t z _ (hw t z)).symm⟩

theorem toAlignment (H : Deformation T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert) : Nonempty (Alignment T Z) := by
  obtain ⟨w,_,_,hw⟩ := H.g.restrict wallEmb wallEmb H.wallPres
  have et : IsEmbedding (keptTop T) := (topEmbedding T).comp IsEmbedding.subtypeVal
  have ez : IsEmbedding (keptTop Z) := (topEmbedding Z).comp IsEmbedding.subtypeVal
  obtain ⟨f,hf⟩ := H.c.restrictPlots (keptPlots a) et ez (keptTopPlots T) (keptTopPlots Z)
    H.keptPres (fun x => H.startTop x.val)
  obtain ⟨g,hg⟩ := H.g.restrictPlots (wallPlots q k) freeEmb freeEmb freePlots freePlots
    (fun t x => by rw [freeRange,freeRange,H.freePres]) (fun x => H.startBlock _)
  have fixF (t : ℝ) (x : complement a) (z : Rim k q) (e : x.val = a.a (rim z)) :
      f.path t x = x := by
    apply ez.injective
    rw [← hf]
    unfold keptTop
    rw [e]
    exact H.common t _ _ (H.fixed t z)
  have fixG (t : ℝ) (z : Rim k q) : g.path t (rim z.swap) = rim z.swap := by
    apply freeEmb.injective
    rw [← hg]
    exact H.fixed t z
  obtain ⟨b,bl,br⟩ := glueMotion T.step.endMap f g fixF fixG
  refine ⟨⟨H.r,H.pos,H.c.path 1,H.g.path 1,w 1,H.c.smooth 1,H.g.smooth 1,
    H.boundaryPres,fun x => (H.freePres 1 x).symm,H.bottom,
    fun z => H.common 1 z _ (hw 1 z),hw 1,fun z => wallEmb.injective
      ((hw 1 _).symm.trans (H.fixed 1 z)),H.left,H.right,b,?_,?_⟩⟩
  · exact fun x => ⟨f.path 1 x,hf 1 x,(bl 1 x).trans (congrFun hk _)⟩
  · exact fun x => ⟨g.path 1 x,hg 1 x,(br 1 x).trans (congrFun hi _)⟩

end Deformation

namespace Change
variable {X Y V : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  {P : Plots X} {Q : Plots Y} {A : Plots V}

def refl (P : Plots X) : Change P P where
  path _ := Homeomorph.refl X
  cont := continuous_snd
  back := continuous_snd
  plots _ _ _ _ := Iff.rfl

def symm (f : Change P Q) : Change Q P where
  path t := (f.path t).symm
  cont := f.back
  back := f.cont
  plots p τ x ht := by
    have h := f.plots (fun y => (f.path (τ y)).symm (p y)) τ x ht
    simpa only [Homeomorph.apply_symm_apply] using h.symm

def trans (f : Change P Q) (g : Change Q A) : Change P A where
  path t := (f.path t).trans (g.path t)
  cont := g.cont.comp (continuous_fst.prodMk f.cont)
  back := f.back.comp (continuous_fst.prodMk g.back)
  plots p τ x ht := (f.plots p τ x ht).trans (g.plots _ τ x ht)
end Change

namespace Transport
variable {E : Cobordism L M} {T : Trace a C} {Z : Trace a D} {U : Trace a E}

def refl (T : Trace a C) : Transport T T where
  c := Change.refl _
  g := Change.refl _
  startTop _ := rfl
  startBlock _ := rfl
  top _ _ := Iff.rfl
  wallPres _ _ := Iff.rfl
  freePres _ _ := Iff.rfl
  common _ _ _ h := congrArg (T.top.map ∘ a.a) (wallEmb.injective h)
  fixed _ _ := rfl
  bottom _ := rfl
  boundaryPres _ := Iff.rfl

def symm (F : Transport T Z) : Transport Z T where
  c := F.c.symm
  g := F.g.symm
  startTop x := (F.c.path 0).symm_apply_eq.mpr (F.startTop x).symm
  startBlock x := (F.g.path 0).symm_apply_eq.mpr (F.startBlock x).symm
  top t x := by
    simpa only [Change.symm,Homeomorph.apply_symm_apply] using (F.top t ((F.c.path t).symm x)).symm
  wallPres t x := by
    simpa only [Change.symm,Homeomorph.apply_symm_apply] using (F.wallPres t ((F.g.path t).symm x)).symm
  freePres t x := by
    simpa only [Change.symm,Homeomorph.apply_symm_apply] using (F.freePres t ((F.g.path t).symm x)).symm
  common t z y h := (F.c.path t).symm_apply_eq.mpr
    (F.common t y z ((F.g.path t).symm_apply_eq.mp h).symm).symm
  fixed t z := (F.g.path t).symm_apply_eq.mpr (F.fixed t z).symm
  bottom x := (F.c.path 1).symm_apply_eq.mpr (F.bottom x).symm
  boundaryPres x := by
    simpa only [Change.symm,Homeomorph.apply_symm_apply] using (F.boundaryPres ((F.c.path 1).symm x)).symm

def trans (F : Transport T Z) (G : Transport Z U) : Transport T U where
  c := F.c.trans G.c
  g := F.g.trans G.g
  startTop x := (congrArg (G.c.path 0) (F.startTop x)).trans (G.startTop x)
  startBlock x := (congrArg (G.g.path 0) (F.startBlock x)).trans (G.startBlock x)
  top t x := (G.top t _).trans (F.top t x)
  wallPres t x := (G.wallPres t _).trans (F.wallPres t x)
  freePres t x := (G.freePres t _).trans (F.freePres t x)
  common t z y h := by
    obtain ⟨w,hw⟩ := (F.wallPres t (wall z)).mpr (mem_range_self z)
    exact (congrArg (G.c.path t) (F.common t z w hw.symm)).trans
      (G.common t w y ((congrArg (G.g.path t) hw).trans h))
  fixed t z := (congrArg (G.g.path t) (F.fixed t z)).trans (G.fixed t z)
  bottom x := (congrArg (G.c.path 1) (F.bottom x)).trans (G.bottom x)
  boundaryPres x := (F.boundaryPres x).trans (G.boundaryPres _)
end Transport

/-- Use the source parameter domains throughout the interpolation.
Only values on some smaller square are relevant. -/
structure Patch (T : Trace a C) (Z : Trace a D) where
  left : Rim k q × leftHalf T.step.glue.rounding.radius → Z.cylinder.X
  right : Rim k q × quadrant T.step.glue.rounding.radius → Handle k q

namespace Patch
variable {E : Cobordism L M} {T : Trace a C} {Z : Trace a D} {U : Trace a E}

def initial (T : Trace a C) : Patch T T :=
  ⟨T.step.glue.rounding.left,T.step.glue.rounding.right⟩

def Related (P : Patch T Z) (Q : Patch T U) : Prop :=
  ∃ (F : Transport Z U) (r : ℝ), 0 < r ∧
    (∀ p, p.2.val ∈ square r → F.c.path 1 (P.left p) = Q.left p) ∧
    (∀ p, p.2.val ∈ square r → F.g.path 1 (P.right p) = Q.right p)

theorem Related.symm {P : Patch T Z} {Q : Patch T U} (h : Related P Q) : Related Q P := by
  obtain ⟨F,r,hr,l,g⟩ := h
  exact ⟨F.symm,r,hr,fun p hp => (F.c.path 1).symm_apply_eq.mpr (l p hp).symm,
    fun p hp => (F.g.path 1).symm_apply_eq.mpr (g p hp).symm⟩

theorem Related.trans {B : Cobordism L M} {V : Trace a B}
    {P : Patch T Z} {Q : Patch T U} {S : Patch T V}
    (h : Related P Q) (j : Related Q S) : Related P S := by
  obtain ⟨F,r,hr,l,g⟩ := h
  obtain ⟨G,s,hs,m,b⟩ := j
  have small {p : Plane} (hp : p ∈ square (min r s)) : p ∈ square r ∧ p ∈ square s :=
    ⟨⟨(lt_min_iff.mp hp.1).1,(lt_min_iff.mp hp.2).1⟩,
     ⟨(lt_min_iff.mp hp.1).2,(lt_min_iff.mp hp.2).2⟩⟩
  exact ⟨F.trans G,min r s,lt_min hr hs,
    fun p hp => (congrArg (G.c.path 1) (l p (small hp).1)).trans (m p (small hp).2),
    fun p hp => (congrArg (G.g.path 1) (g p (small hp).1)).trans (b p (small hp).2)⟩

theorem propagate (P : unitInterval → Patch T Z)
    (h : Related (initial T) (P 0))
    (step : ∀ s, ∀ᶠ t in 𝓝 s, Related (P s) (P t)) :
    Related (initial T) (P 1) := by
  let A : Set unitInterval := {t | Related (initial T) (P t)}
  have ha : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (step s).mono fun _ ht h' => hs (Related.trans h' ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (step s).mono fun _ ht => Related.trans hs ht
  exact (show (1 : unitInterval) ∈ A from ha.eq_univ ⟨0,h⟩ ▸ mem_univ _)

theorem finish (P : unitInterval → Patch T Z)
    (h : Related (initial T) (P 0))
    (step : ∀ s, ∀ᶠ t in 𝓝 s, Related (P s) (P t))
    {δ : ℝ} (hd : 0 < δ)
    (l : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square δ →
      (P 1).left (z,p) = Z.step.glue.rounding.left (z,t))
    (g : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square δ →
      (P 1).right (z,p) = Z.step.glue.rounding.right (z,t))
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert) : Nonempty (Alignment T Z) := by
  obtain ⟨F,r,hr,hl,hg⟩ := propagate P h step
  have small {p : Plane} (hp : p ∈ square (min r δ)) : p ∈ square r ∧ p ∈ square δ :=
    ⟨⟨(lt_min_iff.mp hp.1).1,(lt_min_iff.mp hp.2).1⟩,
     ⟨(lt_min_iff.mp hp.1).2,(lt_min_iff.mp hp.2).2⟩⟩
  exact Deformation.toAlignment ⟨F,min r δ,lt_min hr hd,
    fun z p t e hp => (hl (z,p) (small hp).1).trans (l z p t e (small hp).2),
    fun z p t e hp => (hg (z,p) (small hp).1).trans (g z p t e (small hp).2)⟩ hk hi

end Patch


theorem mapInterior {W Y : Body.{u} (d+1)} (F : W.X ≃ₜ Y.X) (x : W.X)
    (h : x ∈ manifoldInterior W.smooth) : F x ∈ manifoldInterior Y.smooth := by
  obtain ⟨c,_,hx,hi⟩ := h
  let B : Euclidean (d+1) ≃L[ℝ] EuclideanSpace ℝ (Fin (d+1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,ModelData.Euclidean])
  let e := (InteriorInverse.ambientChart c).trans B.toHomeomorph.toOpenPartialHomeomorph
  have m : x ∈ e.source := ⟨⟨hx,hi⟩,mem_univ _⟩
  obtain ⟨l,hl,hy⟩ := Y.smooth.smoothStructure.property.1.1 (F x)
  let U := e.target ∩ e.symm ⁻¹' (F ⁻¹' l.source)
  have ou : IsOpen U := e.symm.isOpen_inter_preimage (l.open_source.preimage F.continuous)
  have mx : e x ∈ U := ⟨e.map_source m,show F (e.symm (e x)) ∈ l.source by
    rwa [e.left_inv m]⟩
  let f : U → Y.X := fun z => F (e.symm z.val)
  have cf : Continuous f := F.continuous.comp
    (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.1))
  let j : U → Euclidean (d+1) := fun z => (l (f z)).val
  have cj : Continuous j := continuous_subtype_val.comp
    (l.continuousOn.comp_continuous cf (fun z => z.property.2))
  have ij : Function.Injective j := fun y z h => Subtype.ext
    (e.symm.injOn y.property.1 z.property.1 (F.injective
      (l.injOn y.property.2 z.property.2 (Subtype.ext h))))
  have op := (P202.InvarianceDomain.invarianceDomain (d+1) (Nat.succ_pos _) _ ou
    (B ∘ j) (B.continuous.comp cj) (B.injective.comp ij)).2.1
  rw [range_comp] at op
  have oj : IsOpen (range j) := B.toHomeomorph.isOpen_image.mp op
  exact ⟨l,hl,hy,interior_maximal (t := range j)
    (by rintro _ ⟨y,rfl⟩; exact (l (f y)).property) oj
    ⟨⟨_,mx⟩,by simp only [j,f,e.left_inv m]⟩⟩

theorem mapBoundary {W Y : Body.{u} (d+1)} (F : W.X ≃ₜ Y.X) (x : W.X) :
    x ∈ boundary W.smooth ↔ F x ∈ boundary Y.smooth := by
  apply not_iff_not.mp
  change x ∈ (intrinsicBoundary W.smooth)ᶜ ↔ F x ∈ (intrinsicBoundary Y.smooth)ᶜ
  rw [compl_intrinsicBoundary,compl_intrinsicBoundary]
  exact ⟨mapInterior F x,fun h => by simpa using mapInterior (W := Y) (Y := W) F.symm (F x) h⟩

def param (T : Trace a C) : L.X × unitInterval ≃ₜ T.cylinder.X :=
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective T.parametrization
    ⟨T.product.1.1.injective,T.product.2⟩) T.product.1.1.continuous T.product.1.1.isOpenMap

def baseMap (T : Trace a C) (Z : Trace a D) := (param T).symm.trans (param Z)

theorem base_apply (T : Trace a C) (Z : Trace a D) (p) :
    baseMap T Z (T.parametrization p) = Z.parametrization p :=
  congrArg (param Z) ((param T).symm_apply_apply p)

theorem base_top (T : Trace a C) (Z : Trace a D) (x) :
    baseMap T Z (T.top.map x) = Z.top.map x := by rw [T.level,Z.level,base_apply]

def baseChange (T : Trace a C) (Z : Trace a D) :
    Change (charts T.cylinder.smooth) (charts Z.cylinder.smooth) where
  path _ := baseMap T Z
  cont := (baseMap T Z).continuous.comp continuous_snd
  back := (baseMap T Z).symm.continuous.comp continuous_snd
  plots := by
    intro n s p τ x _
    let l := (param T).symm ∘ p
    have e : T.parametrization ∘ l = p := funext fun y => (param T).apply_symm_apply _
    have h := (T.product.1.2 _ n s l x rfl).symm.trans (Z.product.1.2 _ n s l x rfl)
    rw [e] at h
    exact h

def baseTransport (T : Trace a C) (Z : Trace a D) : Transport T Z where
  c := baseChange T Z
  g := Change.refl _
  startTop := base_top T Z
  startBlock _ := rfl
  top _ x := by
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(baseMap T Z).injective ((base_top T Z y).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,(base_top T Z y).symm⟩
  wallPres _ _ := Iff.rfl
  freePres _ _ := Iff.rfl
  common _ z y h := (base_top T Z _).trans (congrArg (Z.top.map ∘ a.a) (wallEmb.injective h))
  fixed _ _ := rfl
  bottom x := base_apply T Z (x,0)
  boundaryPres := mapBoundary (W := T.cylinder) (Y := Z.cylinder) (baseMap T Z)


theorem leftRight (T : Trace a C)
    (p : Rim k q × leftHalf T.step.glue.rounding.radius)
    (b : Rim k q × quadrant T.step.glue.rounding.radius) :
    T.step.glue.old (T.step.glue.rounding.left p) =
      T.step.glue.block (T.step.glue.rounding.right b) ↔
    p.1 = b.1 ∧ p.2.val = b.2.val := by
  rw [T.step.glue.rounding.oldChart,T.step.glue.rounding.blockChart,
    T.step.glue.rounding.product.1.injective.eq_iff,Prod.mk.injEq,
    T.step.glue.rounding.change.injective.eq_iff]
  exact and_congr_right fun _ => ⟨fun h => congrArg Subtype.val h,fun h => by apply Subtype.ext; exact h⟩

theorem base_common (T : Trace a C) (Z : Trace a D)
    (p : Rim k q × leftHalf T.step.glue.rounding.radius)
    (b : Rim k q × quadrant T.step.glue.rounding.radius)
    (p' : Rim k q × leftHalf Z.step.glue.rounding.radius)
    (b' : Rim k q × quadrant Z.step.glue.rounding.radius)
    (hl : baseMap T Z (T.step.glue.rounding.left p) = Z.step.glue.rounding.left p')
    (hr : T.step.glue.rounding.right b = Z.step.glue.rounding.right b')
    (h : p.1 = b.1 ∧ p.2.val = b.2.val) :
    p'.1 = b'.1 ∧ p'.2.val = b'.2.val := by
  obtain ⟨w,hw,ew⟩ := (T.step.glue.meet _ _).mp ((leftRight T p b).mpr h)
  exact (leftRight Z p' b').mp ((Z.step.glue.meet _ _).mpr
    ⟨w,(base_top T Z (a.a w)).symm.trans ((congrArg (baseMap T Z) hw).trans hl),
      ew.trans hr⟩)

theorem centerLeft (T : Trace a C) (z : Rim k q)
    (h : (0 : Plane) ∈ square T.step.glue.rounding.radius) :
    T.step.glue.rounding.left (z,⟨0,h,le_rfl⟩) = T.top.map (a.a (rim z)) := by
  let b : Rim k q × quadrant T.step.glue.rounding.radius := (z,⟨0,h,le_rfl,le_rfl⟩)
  apply T.step.glue.oldEmb.injective
  exact ((leftRight T _ b).mpr ⟨rfl,rfl⟩).trans
    ((T.step.glue.meet _ _).mpr ⟨rim z,rfl,(T.step.glue.rounding.center b rfl).symm⟩).symm

theorem zeroSquare (T : Trace a C) : (0 : Plane) ∈ square T.step.glue.rounding.radius := by
  have h := T.step.glue.rounding.pos.trans T.step.glue.rounding.small
  exact ⟨by simpa using h,by simpa using h⟩

theorem uniformSquare {S : Set Plane} (h : (0 : Plane) ∈ S)
    {U : Set (Rim k q × S)} (ho : IsOpen U) (hc : ∀ z, (z,⟨0,h⟩) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Rim k q × S, p.2.val ∈ square r → p ∈ U := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  let o : S := ⟨0,h⟩
  have ev : ∀ᶠ p in 𝓝 o, ∀ z ∈ (univ : Set (Rim k q)), (z,p) ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact continuous_swap.continuousAt.eventually (ho.eventually_mem (hc z))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨r,hr,fun p hp => hs (a := p.2) ?_ p.1 (mem_univ _)⟩
  change dist p.2.val (0 : Plane) < r
  rwa [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]

theorem baseOverlap (T : Trace a C) (Z : Trace a D) :
    ∃ r : ℝ, 0 < r ∧
      (∀ p : Rim k q × leftHalf T.step.glue.rounding.radius, p.2.val ∈ square r →
        baseMap T Z (T.step.glue.rounding.left p) ∈ range Z.step.glue.rounding.left) ∧
      (∀ p : Rim k q × quadrant T.step.glue.rounding.radius, p.2.val ∈ square r →
        T.step.glue.rounding.right p ∈ range Z.step.glue.rounding.right) := by
  obtain ⟨r,hr,hl⟩ := uniformSquare (S := leftHalf T.step.glue.rounding.radius)
    ⟨zeroSquare T,le_rfl⟩ (Z.step.glue.rounding.leftProduct.1.isOpen_range.preimage
      ((baseMap T Z).continuous.comp T.step.glue.rounding.leftProduct.1.continuous)) (by
        intro z
        exact ⟨(z,⟨0,zeroSquare Z,le_rfl⟩),(centerLeft Z z (zeroSquare Z)).trans
          ((base_top T Z _).symm.trans (congrArg (baseMap T Z) (centerLeft T z (zeroSquare T)).symm))⟩)
  obtain ⟨s,hs,hg⟩ := uniformSquare (S := quadrant T.step.glue.rounding.radius)
    ⟨zeroSquare T,le_rfl,le_rfl⟩ (Z.step.glue.rounding.rightProduct.1.isOpen_range.preimage
      T.step.glue.rounding.rightProduct.1.continuous) (by
        intro z
        exact ⟨(z,⟨0,zeroSquare Z,le_rfl,le_rfl⟩),(Z.step.glue.rounding.center _ rfl).trans
          (T.step.glue.rounding.center (z,⟨0,zeroSquare T,le_rfl,le_rfl⟩) rfl).symm⟩)
  exact ⟨min r s,lt_min hr hs,
    fun p hp => hl p ⟨(lt_min_iff.mp hp.1).1,(lt_min_iff.mp hp.2).1⟩,
    fun p hp => hg p ⟨(lt_min_iff.mp hp.1).2,(lt_min_iff.mp hp.2).2⟩⟩


open Surgery.Radial

def blend {X : Type} [AddCommGroup X] [Module ℝ X] (t : ℝ) (x y : X) : X :=
  (1-t) • x + t • y

open Classical in
def sphereBlend (t : ℝ) (x y : HandleData.Sphere k) : HandleData.Sphere k :=
  if h : blend t x.val y.val ≠ 0 then
    ⟨_,normalizeV_norm h⟩
  else x

@[simp] theorem sphereBlend_zero (x y : HandleData.Sphere k) : sphereBlend 0 x y = x := by
  have h : x.val ≠ 0 := norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)
  apply Subtype.ext
  simp [sphereBlend,blend,h,normalizeV_unit x.property]

@[simp] theorem sphereBlend_one (x y : HandleData.Sphere k) : sphereBlend 1 x y = y := by
  have h : y.val ≠ 0 := norm_ne_zero_iff.mp (y.property.trans_ne one_ne_zero)
  apply Subtype.ext
  simp [sphereBlend,blend,h,normalizeV_unit y.property]

def rimBlend (t : ℝ) (z w : Rim k q) : Rim k q :=
  (sphereBlend t z.1 w.1,sphereBlend t z.2 w.2)

open Classical in
def interpolate {X : Type u} {S : Set Plane} (j : Rim k q × S → X)
    (t : ℝ) (x : X) (z : Rim k q) (p : Plane) : X :=
  if h : x ∈ range j then
    let y := h.choose
    if m : blend t y.2.val p ∈ S then j (rimBlend t y.1 z,⟨_,m⟩) else x
  else x

theorem interpolate_apply {X : Type u} {S : Set Plane} {j : Rim k q × S → X}
    (hj : Function.Injective j) (t : ℝ) (x : X) (z : Rim k q) (p : Plane)
    (y : Rim k q × S) (hy : j y = x) (m : blend t y.2.val p ∈ S) :
    interpolate j t x z p = j (rimBlend t y.1 z,⟨_,m⟩) := by
  have h : x ∈ range j := ⟨y,hy⟩
  have e : h.choose = y := hj (h.choose_spec.trans hy.symm)
  subst y
  simp [interpolate,h,m]

theorem interpolate_zero {X : Type u} {S : Set Plane} {j : Rim k q × S → X}
    (hj : Function.Injective j) (x : X) (z : Rim k q) (p : Plane) :
    interpolate j 0 x z p = x := by
  by_cases h : x ∈ range j
  · obtain ⟨y,rfl⟩ := h
    have m : blend 0 y.2.val p ∈ S := by simp [blend]
    rw [interpolate_apply hj _ _ _ _ y rfl m]
    apply congrArg j
    exact Prod.ext (by simp [rimBlend]) (Subtype.ext (by simp [blend]))
  · simp [interpolate,h]

theorem interpolate_one {X : Type u} {S : Set Plane} {j : Rim k q × S → X}
    (hj : Function.Injective j) (x : X) (z : Rim k q) (p : Plane)
    (h : x ∈ range j) (m : p ∈ S) : interpolate j 1 x z p = j (z,⟨p,m⟩) := by
  obtain ⟨y,rfl⟩ := h
  have b : blend 1 y.2.val p ∈ S := by simpa [blend] using m
  rw [interpolate_apply hj _ _ _ _ y rfl b]
  exact congrArg j (Prod.ext (by simp [rimBlend]) (Subtype.ext (by simp [blend])))

def family (T : Trace a C) (Z : Trace a D) (t : unitInterval) : Patch T Z where
  left p := interpolate Z.step.glue.rounding.left t.val
    (baseMap T Z (T.step.glue.rounding.left p)) p.1 p.2.val
  right p := interpolate Z.step.glue.rounding.right t.val
    (T.step.glue.rounding.right p) p.1 p.2.val

theorem family_start (T : Trace a C) (Z : Trace a D) :
    Patch.Related (Patch.initial T) (family T Z 0) :=
  ⟨baseTransport T Z,1,one_pos,
    fun p _ => (interpolate_zero Z.step.glue.rounding.leftProduct.1.injective
      (baseMap T Z (T.step.glue.rounding.left p)) p.1 p.2.val).symm,
    fun p _ => (interpolate_zero Z.step.glue.rounding.rightProduct.1.injective
      (T.step.glue.rounding.right p) p.1 p.2.val).symm⟩

theorem align_of_steps (T : Trace a C) (Z : Trace a D)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (step : ∀ s, ∀ᶠ t in 𝓝 s, Patch.Related (family T Z s) (family T Z t)) :
    Nonempty (Alignment T Z) := by
  obtain ⟨r,hr,hl,hg⟩ := baseOverlap T Z
  apply Patch.finish (family T Z) (family_start T Z) step hr _ _ hk hi
  · intro z p t e hp
    have h := interpolate_one Z.step.glue.rounding.leftProduct.1.injective _ z p.val
      (hl (z,p) hp) (e.symm ▸ t.property)
    exact h.trans (congrArg (fun v => Z.step.glue.rounding.left (z,v)) (Subtype.ext e))
  · intro z p t e hp
    have h := interpolate_one Z.step.glue.rounding.rightProduct.1.injective _ z p.val
      (hg (z,p) hp) (e.symm ▸ t.property)
    exact h.trans (congrArg (fun v => Z.step.glue.rounding.right (z,v)) (Subtype.ext e))


theorem blend_square {r : ℝ} {x y : Plane} (hx : x ∈ square r) (hy : y ∈ square r)
    (t : unitInterval) : blend t.val x y ∈ square r := by
  have e (p : Plane) : p ∈ square r ↔ p ∈ Metric.ball (0 : Plane) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      max_lt_iff]
    rfl
  exact (e _).mpr (convex_ball (0 : Plane) r ((e _).mp hx) ((e _).mp hy)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val))

theorem blend_wall {r : ℝ} {x y : Plane} (hx : x ∈ leftHalf r) (hx' : x ∈ quadrant r)
    (hy : y ∈ leftHalf r) (hy' : y ∈ quadrant r) (t : unitInterval) :
    blend t.val x y ∈ leftHalf r ∧ blend t.val x y ∈ quadrant r := by
  have h := blend_square hx.1 hy.1 t
  have e : (blend t.val x y).1 = 0 := by
    simp [blend,le_antisymm hx'.2.1 hx.2,le_antisymm hy'.2.1 hy.2]
  exact ⟨⟨h,e.ge⟩,h,e.le,add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) hx'.2.2) (mul_nonneg t.property.1 hy'.2.2)⟩

theorem family_wall (T : Trace a C) (Z : Trace a D) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : unitInterval,
    ∀ (p : Rim k q × leftHalf T.step.glue.rounding.radius)
      (b : Rim k q × quadrant T.step.glue.rounding.radius),
      p.2.val ∈ square r → p.1 = b.1 → p.2.val = b.2.val →
      Z.step.glue.old ((family T Z t).left p) =
        Z.step.glue.block ((family T Z t).right b) := by
  obtain ⟨r,hr,hl,hg⟩ := baseOverlap T Z
  refine ⟨min r Z.step.glue.rounding.radius,lt_min hr
    (Z.step.glue.rounding.pos.trans Z.step.glue.rounding.small),?_⟩
  intro t p b hp hz he
  have hpr : p.2.val ∈ square r := ⟨(lt_min_iff.mp hp.1).1,(lt_min_iff.mp hp.2).1⟩
  have hps : p.2.val ∈ square Z.step.glue.rounding.radius :=
    ⟨(lt_min_iff.mp hp.1).2,(lt_min_iff.mp hp.2).2⟩
  obtain ⟨u,hu⟩ := hl p hpr
  obtain ⟨v,hv⟩ := hg b (he ▸ hpr)
  obtain ⟨ez,ee⟩ := base_common T Z p b u v hu.symm hv.symm ⟨hz,he⟩
  obtain ⟨ml,mr⟩ := blend_wall u.2.property (ee.symm ▸ v.2.property)
    (y := p.2.val) ⟨hps,p.2.property.2⟩ ⟨hps,by rw [he]; exact b.2.property.2⟩ t
  have m : blend t.val v.2.val b.2.val ∈ quadrant Z.step.glue.rounding.radius := by
    rwa [← ee,← he]
  simp only [family,interpolate_apply Z.step.glue.rounding.leftProduct.1.injective
    t.val _ p.1 _ u hu ml,interpolate_apply Z.step.glue.rounding.rightProduct.1.injective
    t.val _ b.1 _ v hv m]
  apply (leftRight Z _ _).mpr
  exact ⟨congrArg₂ (rimBlend t.val) ez hz,congrArg₂ (blend t.val) ee he⟩

theorem sphereBlend_self (x : HandleData.Sphere k) (t : ℝ) : sphereBlend t x x = x := by
  have h : x.val ≠ 0 := norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)
  apply Subtype.ext
  simp [sphereBlend,blend,← add_smul,h,normalizeV_unit x.property]

theorem interpolate_fixed {X : Type u} {S : Set Plane} {j : Rim k q × S → X}
    (hj : Function.Injective j) (t : ℝ) (z : Rim k q) (m : (0 : Plane) ∈ S) :
    interpolate j t (j (z,⟨0,m⟩)) z 0 = j (z,⟨0,m⟩) := by
  have h : blend t (0 : Plane) 0 ∈ S := by simpa [blend] using m
  rw [interpolate_apply hj _ _ _ _ (z,⟨0,m⟩) rfl h]
  exact congrArg j (Prod.ext (by simp [rimBlend,sphereBlend_self])
    (Subtype.ext (by simp [blend])))

theorem family_center (T : Trace a C) (Z : Trace a D) (t : unitInterval) (z : Rim k q) :
    (family T Z t).left (z,⟨0,zeroSquare T,le_rfl⟩) = Z.top.map (a.a (rim z)) ∧
    (family T Z t).right (z,⟨0,zeroSquare T,le_rfl,le_rfl⟩) = wall (rim z) := by
  have l := interpolate_fixed Z.step.glue.rounding.leftProduct.1.injective t.val z
    ⟨zeroSquare Z,le_rfl⟩
  have g := interpolate_fixed Z.step.glue.rounding.rightProduct.1.injective t.val z
    ⟨zeroSquare Z,le_rfl,le_rfl⟩
  rw [centerLeft Z z (zeroSquare Z)] at l
  rw [Z.step.glue.rounding.center _ rfl] at g
  simp only [family,centerLeft T z (zeroSquare T),base_top,T.step.glue.rounding.center
    (z,⟨0,zeroSquare T,le_rfl,le_rfl⟩) rfl]
  exact ⟨l,g⟩


section Small
open Filter
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

def timeTrack (f : ℝ → X → X) (z : ℝ × X) := (z.1, f z.1 z.2)

def plotsAt (P : Plots X) (f : ℝ → X → X) (z : ℝ × X) : Prop :=
  ∀ {m : ℕ} {s : Set (Euclidean m)} (p : s → X) (τ : s → ℝ) (x : s),
    (τ x,p x) = z → ambient id s τ x →
      (P s p x ↔ P s (fun y => f (τ y) (p y)) x)

def LocalStep (P : Plots X) (f : ℝ → X → X) (s : ℝ) : Prop :=
  (∀ x, f s x = x) ∧ ∀ x : X,
    (∃ V ∈ 𝓝 (s,x), InjOn (timeTrack f) V) ∧
    ∀ᶠ p : ℝ × X in 𝓝 (s,x), ContinuousAt (timeTrack f) p ∧
      p.2 ∈ range (f p.1) ∧ plotsAt P f p

theorem LocalStep.uniform {P : Plots X} {f : ℝ → X → X} {s : ℝ} (h : LocalStep P f s) :
    ∀ᶠ t in 𝓝 s, Function.Bijective (f t) ∧
      ∀ x, ContinuousAt (timeTrack f) (t,x) ∧ plotsAt P f (t,x) := by
  have inj : InjOn (timeTrack f) ({s} ×ˢ univ) := by
    rintro ⟨u,x⟩ ⟨hu,_⟩ ⟨v,y⟩ ⟨hv,_⟩
    change u = s at hu
    change v = s at hv
    subst u v
    simp [timeTrack,h.1]
  obtain ⟨O,ho,hs,hi⟩ := inj.exists_isOpen_superset (isCompact_singleton.prod isCompact_univ)
    (by
      rintro ⟨u,x⟩ ⟨hu,_⟩
      change u = s at hu
      subst u
      exact (h.2 x).2.self_of_nhds.1)
    (by
      rintro ⟨u,x⟩ ⟨hu,_⟩
      change u = s at hu
      subst u
      exact (h.2 x).1)
  have ev : ∀ᶠ t in 𝓝 s, ∀ x ∈ (univ : Set X), (t,x) ∈ O ∧
      ContinuousAt (timeTrack f) (t,x) ∧ x ∈ range (f t) ∧ plotsAt P f (t,x) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact (ho.eventually_mem (hs (show (s,x) ∈ {s} ×ˢ univ from
      ⟨rfl,mem_univ x⟩))).and (h.2 x).2
  filter_upwards [ev] with t ht
  have H := fun x => ht x (mem_univ _)
  exact ⟨⟨fun x y e => congrArg Prod.snd (hi (H x).1 (H y).1 (Prod.ext rfl e)),
    fun y => (H y).2.2.1⟩, fun x => ⟨(H x).2.1,(H x).2.2.2⟩⟩

def stepTime (s t u : ℝ) := s + (t-s) * Real.smoothTransition u

theorem stepTime_plot {m : ℕ} {S : Set (Euclidean m)} {τ : S → ℝ} {x : S}
    (h : ambient id S τ x) (s t : ℝ) : ambient id S (stepTime s t ∘ τ) x := by
  obtain ⟨U,ho,hx,g,dg,e⟩ := h
  have d : ContDiff ℝ (⊤ : ℕ∞) (stepTime s t) :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  exact ⟨U,ho,hx,_,d.comp_contDiffOn dg,e.fun_comp (stepTime s t)⟩

theorem LocalStep.change {P : Plots X} {f : ℝ → X → X} {s : ℝ} (h : LocalStep P f s) :
    ∀ᶠ t in 𝓝 s, ∃ F : Change P P, ∀ u x, F.path u x = f (stepTime s t u) x := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h.uniform
  filter_upwards [Metric.ball_mem_nhds s hε] with t ht
  let r : unitInterval → ℝ := fun v => s + (t-s)*v.val
  have cr : Continuous r := by unfold r; fun_prop
  have hr (v : unitInterval) : r v ∈ Metric.ball s ε := by
    rw [Metric.mem_ball,Real.dist_eq] at ht ⊢
    unfold r
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg v.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) v.property.2) ht
  let E (v : unitInterval) := Equiv.ofBijective (f (r v)) (sub (hr v)).1
  let B : unitInterval × X ≃ unitInterval × X := {
    toFun := fun p => (p.1,E p.1 p.2)
    invFun := fun p => (p.1,(E p.1).symm p.2)
    left_inv := fun p => Prod.ext rfl ((E _).symm_apply_apply _)
    right_inv := fun p => Prod.ext rfl ((E _).apply_symm_apply _) }
  have cb : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact continuousAt_fst.prodMk (((sub (hr p.1)).2 p.2).1.snd.comp
      (f := fun p : unitInterval × X => (r p.1,p.2))
      ((cr.comp continuous_fst).prodMk continuous_snd).continuousAt)
  let H := cb.homeoOfEquivCompactToT2
  let v : ℝ → unitInterval := fun u => ⟨Real.smoothTransition u,
    Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have cv : Continuous v := Real.smoothTransition.continuous.subtype_mk _
  let G : ℝ → X ≃ₜ X := fun u => {
    toEquiv := E (v u)
    continuous_toFun := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
    continuous_invFun := (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd }
  refine ⟨⟨G,(H.continuous.comp ((cv.comp continuous_fst).prodMk continuous_snd)).snd,
    (H.symm.continuous.comp ((cv.comp continuous_fst).prodMk continuous_snd)).snd,?_⟩,
    fun _ _ => rfl⟩
  intro m S p τ x hτ
  exact ((sub (hr (v (τ x)))).2 (p x)).2 p _ x rfl (stepTime_plot hτ s t)
end Small


open Filter

theorem stepTime_eventually {s : ℝ} {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 s, P u) :
    ∀ᶠ t in 𝓝 s, ∀ u, P (stepTime s t u) := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds s hε] with t ht u
  apply sub
  rw [Metric.mem_ball,Real.dist_eq] at ht ⊢
  unfold stepTime
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg u)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one u)) ht

def Respects (Z : Trace a D) (c : Z.cylinder.X → Z.cylinder.X)
    (g : Handle k q → Handle k q) : Prop :=
  (∀ x, c x ∈ range Z.top.map ↔ x ∈ range Z.top.map) ∧
  (∀ x, g x ∈ range wall ↔ x ∈ range wall) ∧
  (∀ x, g x ∈ freeFace k q ↔ x ∈ freeFace k q) ∧
  (∀ z y, g (wall z) = wall y → c (Z.top.map (a.a z)) = Z.top.map (a.a y)) ∧
  (∀ z : Rim k q, g (wall (rim z)) = wall (rim z)) ∧
  (∀ x, c (Z.parametrization (x,0)) = Z.parametrization (x,0))

def ExtensionAt (T : Trace a C) (Z : Trace a D) (s : unitInterval) : Prop :=
  ∃ (c : ℝ → Z.cylinder.X → Z.cylinder.X) (g : ℝ → Handle k q → Handle k q),
    LocalStep (charts Z.cylinder.smooth) c s.val ∧ LocalStep (handlePlots k q) g s.val ∧
    (∀ u : unitInterval, Respects Z (c u.val) (g u.val)) ∧
    ∀ᶠ t in 𝓝 s, ∃ r : ℝ, 0 < r ∧
      (∀ p, p.2.val ∈ square r → c t.val ((family T Z s).left p) = (family T Z t).left p) ∧
      (∀ p, p.2.val ∈ square r → g t.val ((family T Z s).right p) = (family T Z t).right p)

theorem ExtensionAt.related {T : Trace a C} {Z : Trace a D} {s : unitInterval}
    (h : ExtensionAt T Z s) :
    ∀ᶠ t in 𝓝 s, Patch.Related (family T Z s) (family T Z t) := by
  let : CompactSpace L.X := L.closed.1
  let : CompactSpace Z.cylinder.X := (param Z).compactSpace
  let : T2Space Z.cylinder.X := Z.cylinder.smooth.topologicalManifold.hausdorff
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let : CompactSpace (Disk q) := Surgery.Radial.ballCompact
  obtain ⟨c,g,hc,hg,hp,he⟩ := h
  have hv : ContinuousAt (Subtype.val : unitInterval → ℝ) s := continuous_subtype_val.continuousAt
  filter_upwards [hv.eventually hc.change,hv.eventually hg.change,
    he] with t hC hG ht
  obtain ⟨A,hA⟩ := hC
  obtain ⟨B,hB⟩ := hG
  have h0 : stepTime s.val t.val 0 = s.val := by simp [stepTime]
  have h1 : stepTime s.val t.val 1 = t.val := by simp [stepTime]
  have pres (u) : Respects Z (A.path u) (B.path u) := by
    rw [funext (hA u),funext (hB u)]
    have hm : stepTime s.val t.val u ∈ unitInterval := by
      have a := convex_Icc (0 : ℝ) 1 s.property t.property
        (sub_nonneg.mpr (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
        (sub_add_cancel 1 _)
      simp only [smul_eq_mul] at a
      rwa [show stepTime s.val t.val u = (1-Real.smoothTransition u)*s.val +
        Real.smoothTransition u*t.val by unfold stepTime; ring]
    exact hp ⟨_,hm⟩
  let F : Transport Z Z := {
    c := A
    g := B
    startTop := fun x => by rw [hA,h0,hc.1]
    startBlock := fun x => by rw [hB,h0,hg.1]
    top := fun u => (pres u).1
    wallPres := fun u => (pres u).2.1
    freePres := fun u => (pres u).2.2.1
    common := fun u => (pres u).2.2.2.1
    fixed := fun u => (pres u).2.2.2.2.1
    bottom := (pres 1).2.2.2.2.2
    boundaryPres := mapBoundary (W := Z.cylinder) (Y := Z.cylinder) (A.path 1) }
  obtain ⟨r,hr,hl,hb⟩ := ht
  refine ⟨F,r,hr,?_,?_⟩
  · intro p hp
    exact (hA 1 _).trans (by rw [h1]; exact hl p hp)
  · intro p hp
    exact (hB 1 _).trans (by rw [h1]; exact hb p hp)

theorem align_of_local (T : Trace a C) (Z : Trace a D)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (h : ∀ s, ExtensionAt T Z s) : Nonempty (Alignment T Z) :=
  align_of_steps T Z hk hi (fun s => (h s).related)


namespace Corner
open scoped ContDiff

section Sign
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compare the two ends of a short segment parallel to a normal axis.
This applies to arbitrary additional parameters, including isotopy time. -/
theorem normal_sign {f : E → ℝ} {p e : E} {l : E →L[ℝ] ℝ}
    (h : HasStrictFDerivAt f l p) (hl : 0 < l e)
    {u : E → ℝ} (hu : ContinuousAt u p) (hp : u p = 0)
    :
    ∀ᶠ x in 𝓝 p, f (x - u x • e) = 0 → (0 ≤ f x ↔ 0 ≤ u x) ∧ (f x ≤ 0 ↔ u x ≤ 0) := by
  have he : 0 < ‖e‖ := norm_pos_iff.mpr (by intro he; simp [he] at hl)
  have est := h.isLittleO.bound (div_pos (half_pos hl) he)
  have ht : Tendsto (fun x => (x, x - u x • e)) (𝓝 p) (𝓝 (p,p)) := by
    have hc := continuousAt_id.prodMk (continuousAt_id.sub (hu.smul (continuousAt_const (y := e))))
    simpa [hp] using hc.tendsto
  filter_upwards [ht.eventually est] with x hx hx0
  change ‖f x - f (x - u x • e) - l (x - (x - u x • e))‖ ≤
    l e / 2 / ‖e‖ * ‖x - (x - u x • e)‖ at hx
  rw [hx0,sub_zero,sub_sub_cancel,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm (l e / 2 / ‖e‖)] at hx
  have eq : |u x| * ‖e‖ * (l e / 2 / ‖e‖) = |u x| * (l e / 2) := by
    rw [mul_assoc,mul_div_cancel₀ _ he.ne']
  rw [eq,abs_le] at hx
  rcases lt_trichotomy (u x) 0 with hn|hn|hn
  · rw [abs_of_neg hn] at hx
    have nf : f x < 0 := by nlinarith [mul_neg_of_neg_of_pos hn hl]
    simp [nf.not_ge,hn.not_ge,hn.le,nf.le]
  · rw [hn,abs_zero,zero_mul,zero_mul,sub_zero,neg_zero] at hx
    simp [hn,le_antisymm hx.2 hx.1]
  · rw [abs_of_pos hn] at hx
    have nf : 0 < f x := by nlinarith [mul_pos hn hl]
    simp [nf.le,hn.le,nf.not_ge,hn.not_ge]

theorem right_nonneg {f : E → ℝ} {p e : E} {l : E →L[ℝ] ℝ}
    (h : HasFDerivAt f l p) (hp : f p = 0)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f (p + t • e)) : 0 ≤ l e := by
  have d : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add p)
  have h' : HasFDerivAt f l (p + (0:ℝ) • e) := by simpa using h
  apply ge_of_tendsto (h'.comp_hasDerivAt 0 d).tendsto_slope_zero_right
  filter_upwards [hf,self_mem_nhdsWithin] with t ht hm
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,hp,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hm)) ht


structure Axes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : E →L[ℝ] ℝ
  v : E →L[ℝ] ℝ
  a : E
  b : E
  ua : u a = 1
  va : v a = 0
  ub : u b = 0
  vb : v b = 1

namespace Axes
variable (A : Axes E) {D : E →L[ℝ] E} {F : E → E} {p : E}

def Fixed (F : E → E) (p : E) : Prop :=
  ∀ᶠ x in 𝓝 p, A.u x = 0 → A.v x = 0 → F x = x

def TangentId (D : E →L[ℝ] E) : Prop :=
  ∀ y, A.u y = 0 → A.v y = 0 → D y = y

theorem tangent (h : HasFDerivAt F D p) (hp : A.u p = 0) (hq : A.v p = 0)
    (hf : A.Fixed F p) : A.TangentId D := by
  intro y hu hv
  have d : HasDerivAt (fun t : ℝ => p + t • y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const y).const_add p)
  have h' : HasFDerivAt F D (p + (0:ℝ) • y) := by simpa using h
  have ht : Tendsto (fun t : ℝ => p + t • y) (𝓝 0) (𝓝 p) := by
    simpa using d.continuousAt.tendsto
  apply (h'.comp_hasDerivAt 0 d).unique
  apply d.congr_of_eventuallyEq
  exact (ht.eventually hf).mono fun t he => he (by simp [hp,hu]) (by simp [hq,hv])

theorem rows (hd : A.TangentId D) (hb : A.u (D A.b) = 0) (x : E) :
    A.u (D x) = A.u x * A.u (D A.a) ∧
    A.v (D x) = A.u x * A.v (D A.a) + A.v x * A.v (D A.b) := by
  have h := hd (x - A.u x • A.a - A.v x • A.b)
    (by simp [A.ua,A.ub]) (by simp [A.va,A.vb])
  have hu := congrArg A.u h
  have hv := congrArg A.v h
  simp only [map_sub,map_smul,smul_eq_mul,hb,A.ua,A.ub,A.va,A.vb] at hu hv
  constructor <;> linarith

theorem diagonal (hd : A.TangentId D) (hb : A.u (D A.b) = 0)
    (hs : Function.Surjective D) (hu : 0 ≤ A.u (D A.a)) (hv : 0 ≤ A.v (D A.b)) :
    0 < A.u (D A.a) ∧ 0 < A.v (D A.b) := by
  have h : 0 < A.u (D A.a) := by
    obtain ⟨x,hx⟩ := hs A.a
    have eq := (A.rows hd hb x).1
    rw [hx,A.ua] at eq
    exact hu.lt_of_ne fun e => one_ne_zero (eq.trans (by rw [← e,mul_zero]))
  obtain ⟨y,hy⟩ := hs A.b
  obtain ⟨e,f⟩ := A.rows hd hb y
  rw [hy,A.ub] at e
  rw [hy,A.vb,(mul_eq_zero.mp e.symm).resolve_right h.ne',zero_mul,zero_add] at f
  exact ⟨h,hv.lt_of_ne fun e' => one_ne_zero (f.trans (by rw [← e',mul_zero]))⟩

theorem injective (hd : A.TangentId D) (hb : A.u (D A.b) = 0)
    (hu : 0 < A.u (D A.a)) (hv : 0 < A.v (D A.b)) : Function.Injective D := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨e,f⟩ := A.rows hd hb y
  rw [hy,map_zero] at e
  have h := (mul_eq_zero.mp e.symm).resolve_right hu.ne'
  rw [hy,map_zero,h,zero_mul,zero_add] at f
  exact (hd y h ((mul_eq_zero.mp f.symm).resolve_right hv.ne')).symm.trans hy


structure Regular (D : E →L[ℝ] E) : Prop where
  tangent : A.TangentId D
  upper : A.u (D A.b) = 0
  first : 0 < A.u (D A.a)
  second : 0 < A.v (D A.b)

theorem Regular.inj {A : Axes E} (h : A.Regular D) : Function.Injective D :=
  A.injective h.tangent h.upper h.first h.second

theorem derivative_ray {G : E → E} {J : E →L[ℝ] E}
    (h : HasFDerivAt G J p) (e : E)
    (he : ∀ᶠ t in 𝓝[≥] (0:ℝ), G (p + t • e) = p + t • e) : J e = e := by
  have d : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add p)
  have h' : HasFDerivAt G J (p + (0:ℝ) • e) := by simpa using h
  change G ∘ (fun t : ℝ => p + t • e) =ᶠ[𝓝[≥] 0] (fun t => p + t • e) at he
  exact (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ ((h'.comp_hasDerivAt 0 d).hasDerivWithinAt.congr_of_eventuallyEq
    (show (fun t : ℝ => p + t • e) =ᶠ[𝓝[≥] 0] G ∘ (fun t => p + t • e) from he.symm)
    (he.eq_of_nhdsWithin (by simp)).symm) d.hasDerivWithinAt

theorem surjective [FiniteDimensional ℝ E] {G : E → E}
    (h : HasFDerivAt F D p) (hg : DifferentiableAt ℝ G (F p))
    (hp : A.u p = 0) (hq : A.v p = 0)
    (he : ∀ᶠ y in 𝓝 p, 0 ≤ A.u y → 0 ≤ A.v y → G (F y) = y) :
    Function.Surjective D := by
  let J := (fderiv ℝ G (F p)).comp D
  have d : HasFDerivAt (G ∘ F) J p := hg.hasFDerivAt.comp _ h
  have hd := A.tangent d hp hq (he.mono fun _ hy a b => hy a.ge b.ge)
  have ray (e : E) (u : 0 ≤ A.u e) (v : 0 ≤ A.v e) : J e = e := by
    have ht : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p + t • e) by fun_prop).tendsto (0:ℝ)
    apply derivative_ray d
    filter_upwards [(ht.eventually he).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t hy ht
    exact hy (by simpa [hp] using mul_nonneg (show 0 ≤ t from ht) u)
      (by simpa [hq] using mul_nonneg (show 0 ≤ t from ht) v)
  have ja := ray A.a (by simp [A.ua]) (by simp [A.va])
  have jb := ray A.b (by simp [A.ub]) (by simp [A.vb])
  have inj := A.injective hd (by rw [jb,A.ub]) (by rw [ja,A.ua]; exact one_pos)
    (by rw [jb,A.vb]; exact one_pos)
  apply (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp
  exact fun x y e => inj (congrArg (fderiv ℝ G (F p)) e)

theorem initial (h : HasFDerivAt F D p) (hs : Function.Surjective D)
    (hp : A.u p = 0) (hq : A.v p = 0) (hf : A.Fixed F p)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ A.u (F (p + t • A.a)))
    (hv : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ A.v (F (p + t • A.b)))
    (hz : ∀ᶠ y in 𝓝 p, A.u y = 0 → A.u (F y) = 0) : A.Regular D := by
  have d := A.tangent h hp hq hf
  have e := hf.self_of_nhds hp hq
  have du := A.u.hasFDerivAt.comp p h
  have dv := A.v.hasFDerivAt.comp p h
  have u := right_nonneg (e := A.a) du ((congrArg A.u e).trans hp) hu
  have v := right_nonneg (e := A.b) dv ((congrArg A.v e).trans hq) hv
  have b : A.u (D A.b) = 0 := by
    have ht : Tendsto (fun t : ℝ => p + t • A.b) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p + t • A.b) by fun_prop).tendsto (0:ℝ)
    have z : ∀ᶠ t in 𝓝[>] (0:ℝ), A.u (F (p + t • A.b)) = 0 :=
      ((ht.eventually hz).filter_mono nhdsWithin_le_nhds).mono fun t ht => ht (by simp [hp,A.ub])
    have b0 := right_nonneg (e := A.b) du ((congrArg A.u e).trans hp)
      (z.mono fun t ht => ht.ge)
    have b1 := right_nonneg (e := A.b) du.neg
      ((congrArg Neg.neg ((congrArg A.u e).trans hp)).trans neg_zero)
      (z.mono fun t ht => neg_nonneg.mpr ht.le)
    exact le_antisymm (neg_nonneg.mp b1) b0
  exact ⟨d,b,(A.diagonal d b hs u v).1,(A.diagonal d b hs u v).2⟩

theorem normal_blend {G : E → E} {J : E →L[ℝ] E} {τ : E → ℝ}
    (h : HasFDerivAt F D p) (g : HasFDerivAt G J p) (dt : DifferentiableAt ℝ τ p)
    (l : E →L[ℝ] ℝ) (hp : l p = 0) (hf : l (F p) = 0)
    (e : ∀ᶠ y in 𝓝 p, l (G y) = (1-τ y) * l (F y) + τ y * l y) (x : E) :
    l (J x) = (1-τ p) * l (D x) + τ p * l x := by
  have d := (((hasFDerivAt_const (1:ℝ) p).sub dt.hasFDerivAt).mul
    (l.hasFDerivAt.comp p h)).add (dt.hasFDerivAt.mul l.hasFDerivAt)
  have eq := (l.hasFDerivAt.comp p g).unique (d.congr_of_eventuallyEq e)
  simpa [hp,hf,mul_comm] using DFunLike.congr_fun eq x

theorem interpolated {G : E → E} {J : E →L[ℝ] E} {τ : E → ℝ}
    (h : HasFDerivAt F D p) (g : HasFDerivAt G J p) (dt : DifferentiableAt ℝ τ p)
    (ht : τ p ∈ unitInterval) (hd : A.Regular D)
    (hp : A.u p = 0) (hq : A.v p = 0) (hf : F p = p) (hg : A.Fixed G p)
    (eu : ∀ᶠ y in 𝓝 p, A.u (G y) = (1-τ y) * A.u (F y) + τ y * A.u y)
    (ev : ∀ᶠ y in 𝓝 p, A.v (G y) = (1-τ y) * A.v (F y) + τ y * A.v y) :
    A.Regular J := by
  have u := normal_blend h g dt A.u hp (hf.symm ▸ hp) eu
  have v := normal_blend h g dt A.v hq (hf.symm ▸ hq) ev
  have pos (c : ℝ) (hc : 0 < c) : 0 < (1-τ p) * c + τ p * 1 := by
    rcases (show 0 ≤ τ p from ht.1).eq_or_lt with h0|h0
    · simpa [← h0] using hc
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hc.le) (mul_pos h0 one_pos)
  exact ⟨A.tangent g hp hq hg,by rw [u,A.ub,hd.upper,mul_zero,mul_zero,zero_add],
    by rw [u,A.ua]; exact pos _ hd.first,by rw [v,A.vb]; exact pos _ hd.second⟩


def Faces (right : Bool) (F : E → E) (p : E) : Prop :=
  ∀ᶠ x in 𝓝 p, (A.u x = 0 → A.u (F x) = 0) ∧
    (right = true → A.v x = 0 → A.v (F x) = 0)

def sector (right : Bool) : Set E :=
  {x | 0 ≤ A.u x ∧ (right = true → 0 ≤ A.v x)}

def correct (right : Bool) (F : E → E) (x : E) : E :=
  F x - A.u (F (x - A.u x • A.a)) • A.a -
    (if right then A.v (F (x - A.v x • A.b)) • A.b else 0)

variable {right : Bool}

theorem correct_faces (right : Bool) (F : E → E) (p : E) :
    A.Faces right (A.correct right F) p := by
  apply Eventually.of_forall
  intro x
  constructor
  · intro h
    cases right <;> simp [correct,h,A.ua,A.ub]
  · rintro rfl h
    simp [correct,h,A.va,A.vb]

theorem correct_eq (hp : A.u p = 0) (hq : A.v p = 0)
    (h : ∀ᶠ x in 𝓝 p, x ∈ A.sector right →
      (A.u x = 0 → A.u (F x) = 0) ∧ (right = true → A.v x = 0 → A.v (F x) = 0)) :
    ∀ᶠ x in 𝓝 p, x ∈ A.sector right → A.correct right F x = F x := by
  have ta : Tendsto (fun x => x - A.u x • A.a) (𝓝 p) (𝓝 p) := by
    simpa [hp] using (show Continuous (fun x => x - A.u x • A.a) by fun_prop).tendsto p
  have tb : Tendsto (fun x => x - A.v x • A.b) (𝓝 p) (𝓝 p) := by
    simpa [hq] using (show Continuous (fun x => x - A.v x • A.b) by fun_prop).tendsto p
  filter_upwards [ta.eventually h,tb.eventually h] with x ha hb hx
  have ea := (ha ⟨by simp [A.ua],fun r => by simpa [A.va] using hx.2 r⟩).1 (by simp [A.ua])
  cases right
  · simp [correct,ea]
  · have eb := (hb ⟨by simpa [A.ub] using hx.1,fun _ => by simp [A.vb]⟩).2 rfl (by simp [A.vb])
    simp [correct,ea,eb]

theorem correct_smooth (right : Bool) (hp : A.u p = 0) (hq : A.v p = 0)
    (h : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (A.correct right F) p := by
  have ha : ContDiffAt ℝ ∞ F (p - A.u p • A.a) := by simpa [hp] using h
  have hb : ContDiffAt ℝ ∞ F (p - A.v p • A.b) := by simpa [hq] using h
  have ca := ha.comp p (f := fun x => x - A.u x • A.a) (by fun_prop)
  have cb := hb.comp p (f := fun x => x - A.v x • A.b) (by fun_prop)
  simp only [Function.comp_def] at ca cb
  unfold correct
  cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero] <;> fun_prop

def sameSigns (x y : ℝ) := (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0)

theorem signs (hp : A.u p = 0) (hq : A.v p = 0) (hf : A.Fixed F p)
    (h : HasStrictFDerivAt F D p) (hd : A.Regular D) (fac : A.Faces right F p) :
    ∀ᶠ x in 𝓝 p, sameSigns (A.u (F x)) (A.u x) ∧
      (right = true ∨ A.u x = 0 → sameSigns (A.v (F x)) (A.v x)) := by
  have hu := normal_sign (e := A.a) (A.u.hasStrictFDerivAt.comp p h) hd.first
    A.u.continuous.continuousAt hp
  have hv := normal_sign (e := A.b) (A.v.hasStrictFDerivAt.comp p h) hd.second
    A.v.continuous.continuousAt hq
  have ta : Tendsto (fun x => x - A.u x • A.a) (𝓝 p) (𝓝 p) := by
    simpa [hp] using (show Continuous (fun x => x - A.u x • A.a) by fun_prop).tendsto p
  have tb : Tendsto (fun x => x - A.v x • A.b) (𝓝 p) (𝓝 p) := by
    simpa [hq] using (show Continuous (fun x => x - A.v x • A.b) by fun_prop).tendsto p
  filter_upwards [hu,hv,ta.eventually fac,tb.eventually fac,tb.eventually hf]
    with x u v a b g
  refine ⟨u (a.1 (by simp [A.ua])),?_⟩
  rintro (r|z) <;> apply v
  · exact b.2 r (by simp [A.vb])
  · have e := g (by simp [z,A.ub]) (by simp [A.vb])
    simp [e,A.vb]

theorem inverse [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ F U) (hx : p ∈ U) (hd : A.Regular (fderiv ℝ F p))
    (hp : A.u p = 0) (hq : A.v p = 0) (fix : A.Fixed F p) (fac : A.Faces right F p) :
    ∃ j : OpenPartialHomeomorph E E, p ∈ j.source ∧ (j : E → E) = F ∧
      ContDiffOn ℝ ∞ j.symm j.target ∧
      (∀ x ∈ j.source, j x ∈ A.sector right ↔ x ∈ A.sector right) := by
  obtain ⟨j,hj,ej,dj⟩ := smoothInverse ho hf hx hd.inj
  have s := A.signs hp hq fix ((hf.contDiffAt (ho.mem_nhds hx)).hasStrictFDerivAt
    (by simp)) hd fac
  obtain ⟨V,hv,ov,mv⟩ := mem_nhds_iff.mp s
  refine ⟨j.restrOpen V ov,⟨hj,mv⟩,ej,dj.mono (fun _ h => h.1),?_⟩
  intro x hx'
  change j x ∈ _ ↔ _
  rw [ej]
  exact and_congr (hv hx'.2).1.1 (forall_congr' fun e => ((hv hx'.2).2 (.inl e)).1)

end Axes
end Sign

/-- A plot comparison gives an honest ambient extension of the coordinate
transition at every point of the overlap, without an extension hypothesis. -/
theorem transition {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : X → E} {j : Y → F} {b : X → Z} {c : Y → Z} {P : Plots Z}
    (hi : IsEmbedding i)
    (hb : openProduct (ambient i) P b) (hc : openProduct (ambient j) P c)
    (x : X) (hx : b x ∈ range c) :
    ∃ (G : E → F) (U : Set E), IsOpen U ∧ i x ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      ∀ᶠ y in 𝓝 (i x), ∀ w, i w = y → ∃ t, G y = j t ∧ b w = c t := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] Euclidean n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,ModelData.Euclidean,n])
  let S := b ⁻¹' range c
  have os : IsOpen S := hc.1.isOpen_range.preimage hb.1.continuous
  let I := e ∘ i ∘ (Subtype.val : S → X)
  have hI : Function.Injective I :=
    e.injective.comp (hi.injective.comp Subtype.val_injective)
  let a := Equiv.ofInjective I hI
  let f : range I → X := Subtype.val ∘ a.symm
  choose g hg using fun y : range I => (show b (f y) ∈ range c from (a.symm y).property)
  let p : range I := a ⟨x,hx⟩
  have h : ambient i (range I) f p := by
    refine ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,?_⟩
    filter_upwards with y
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg Subtype.val (a.apply_symm_apply y)).symm
  have h' := (hb.2 _ n _ f p rfl).mp h
  rw [show b ∘ f = c ∘ g from (funext hg).symm] at h'
  obtain ⟨V,ov,hp,G,dG,hG⟩ := (hc.2 _ n _ g p rfl).mpr h'
  rw [nhds_subtype_eq_comap] at hG
  obtain ⟨W,hw,eq⟩ := Filter.mem_comap.mp hG
  refine ⟨G ∘ e,e ⁻¹' V,ov.preimage e.continuous,hp,
    dG.comp e.contDiff.contDiffOn (fun _ h => h),?_⟩
  have ev : ∀ᶠ y in 𝓝 (i x), ∀ w, i w = y → w ∈ S := by
    have m : S ∈ 𝓝 x := os.mem_nhds hx
    rw [hi.toIsInducing.nhds_eq_comap] at m
    obtain ⟨R,hr,hR⟩ := mem_comap.mp m
    filter_upwards [hr] with y hy w e'
    exact hR (show i w ∈ R by rwa [e'])
  have ew : W ∈ 𝓝 (e (i x)) := hw
  filter_upwards [ev,e.continuous.continuousAt ew] with y hy hW w rfl
  let z : S := ⟨w,hy w rfl⟩
  exact ⟨g (a z),eq (a := a z) hW,by
    rw [hg]
    exact congrArg b (congrArg Subtype.val (a.symm_apply_apply z)).symm⟩

abbrev Ambient (k q : ℕ) := V k × V q × Plane
abbrev Full (k q : ℕ) := ℝ × Ambient k q
abbrev Domain (k q : ℕ) (S : Set Plane) := Rim k q × S

def coords {S : Set Plane} (p : Domain k q S) : Ambient k q :=
  (p.1.1.val,p.1.2.val,p.2.val)

theorem coords_emb {S : Set Plane} : IsEmbedding (@coords k q S) := by
  have h := (IsEmbedding.subtypeVal (p := fun x : V k => ‖x‖ = 1)).prodMap
    ((IsEmbedding.subtypeVal (p := fun x : V q => ‖x‖ = 1)).prodMap
      (IsEmbedding.subtypeVal (p := fun x : Plane => x ∈ S)))
  exact h.comp (Homeomorph.prodAssoc _ _ _).isEmbedding

def origin (z : Rim k q) : Ambient k q := (z.1.val,z.2.val,0)

def axes (k q : ℕ) (r : Bool) : Axes (Full k q) where
  u := if r then -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (V q) Plane).comp
        ((ContinuousLinearMap.snd ℝ (V k) (V q × Plane)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Ambient k q))))) else
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (V q) Plane).comp
        ((ContinuousLinearMap.snd ℝ (V k) (V q × Plane)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Ambient k q))))
  v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (V q) Plane).comp
        ((ContinuousLinearMap.snd ℝ (V k) (V q × Plane)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Ambient k q))))
  a := (0,0,0,if r then -1 else 1,0)
  b := (0,0,0,0,1)
  ua := by cases r <;> simp
  va := rfl
  ub := by cases r <;> simp
  vb := rfl

@[simp] theorem axes_u (r : Bool) (x : Full k q) :
    (axes k q r).u x = if r then -x.2.2.2.1 else x.2.2.2.1 := by cases r <;> rfl
@[simp] theorem axes_v (r : Bool) (x : Full k q) : (axes k q r).v x = x.2.2.2.2 := rfl

def zone (r : Bool) (ρ : ℝ) := if r then quadrant ρ else leftHalf ρ

theorem zone_iff (r : Bool) (ρ : ℝ) (x : Full k q) :
    x.2.2.2 ∈ zone r ρ ↔ x.2.2.2 ∈ square ρ ∧ x ∈ (axes k q r).sector r := by
  cases r <;> simp [zone,leftHalf,quadrant,Axes.sector]; tauto


def project (x : Full k q) : Ambient k q := (normalizeV x.2.1,normalizeV x.2.2.1,x.2.2.2)
def restore (x : Full k q) (w : Ambient k q) : Full k q :=
  (x.1,‖x.2.1‖ • w.1,‖x.2.2.1‖ • w.2.1,w.2.2)
def Nonzero (x : Full k q) := x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0

theorem norm_one_ne_zero {x : V k} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)

theorem normalized_smul {x : V k} {y : V k} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    normalizeV (‖x‖ • y) = y := by
  rw [normalizeV,norm_smul,Real.norm_of_nonneg (norm_nonneg _),hy,mul_one,smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem project_restore {S : Set Plane} {x : Full k q} (hx : Nonzero x) (y : Domain k q S) :
    project (restore x (coords y)) = coords y := by
  exact Prod.ext (normalized_smul hx.1 y.1.1.property)
    (Prod.ext (normalized_smul hx.2 y.1.2.property) rfl)

theorem restore_project {x : Full k q} (hx : Nonzero x) : restore x (project x) = x := by
  simp [restore,project,normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx.1),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx.2)]

theorem restore_twice {S : Set Plane} (x : Full k q) (y : Domain k q S) (w : Ambient k q) :
    restore (restore x (coords y)) w = restore x w := by
  simp [restore,coords,norm_smul,y.1.1.property,y.1.2.property]

theorem project_smooth : ContDiffOn ℝ ∞ (@project k q) {x | Nonzero x} := by
  have a : ContDiffOn ℝ ∞ (fun x : Full k q => x.2.1) {x | Nonzero x} := by fun_prop
  have b : ContDiffOn ℝ ∞ (fun x : Full k q => x.2.2.1) {x | Nonzero x} := by fun_prop
  exact (((a.norm ℝ (fun _ h => h.1)).inv
    (fun _ h => norm_ne_zero_iff.mpr h.1)).smul a).prodMk
    ((((b.norm ℝ (fun _ h => h.2)).inv
      (fun _ h => norm_ne_zero_iff.mpr h.2)).smul b).prodMk (by fun_prop))

theorem restore_smooth {U : Set (Full k q)} (hu : ∀ x ∈ U, Nonzero x)
    {G : Full k q → Ambient k q} (dg : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x => restore x (G x)) U := by
  have a : ContDiffOn ℝ ∞ (fun x : Full k q => x.2.1) U := by fun_prop
  have b : ContDiffOn ℝ ∞ (fun x : Full k q => x.2.2.1) U := by fun_prop
  exact contDiffOn_fst.prodMk (((a.norm ℝ (fun x h => (hu x h).1)).smul dg.fst).prodMk
    (((b.norm ℝ (fun x h => (hu x h).2)).smul dg.snd.fst).prodMk dg.snd.snd))

theorem open_nonzero : IsOpen {x : Full k q | Nonzero x} :=
  (isOpen_ne_fun (show Continuous (fun x : Full k q => x.2.1) by fun_prop)
    continuous_const).inter
  (isOpen_ne_fun (show Continuous (fun x : Full k q => x.2.2.1) by fun_prop)
    continuous_const)

theorem center_nz (s : ℝ) (z : Rim k q) : Nonzero (s,origin z) :=
  ⟨norm_one_ne_zero z.1.property,norm_one_ne_zero z.2.property⟩

theorem project_center (s : ℝ) (z : Rim k q) : project (s,origin z) = origin z :=
  Prod.ext (normalizeV_unit z.1.property) (Prod.ext (normalizeV_unit z.2.property) rfl)

theorem zero_zone {ρ : ℝ} (r : Bool) (h : 0 < ρ) : (0 : Plane) ∈ zone r ρ := by
  cases r <;> simp [zone,leftHalf,quadrant,square,h]

theorem small_square {ρ : ℝ} (h : 0 < ρ) (s : ℝ) (z : Rim k q) :
    ∀ᶠ x : Full k q in 𝓝 (s,origin z), x.2.2.2 ∈ square ρ := by
  have o : IsOpen (square ρ) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  exact (o.preimage (show Continuous (fun x : Full k q => x.2.2.2) by fun_prop)).eventually_mem
    (show (0:Plane) ∈ square ρ by simp [square,h])

theorem project_mem (r : Bool) {ρ : ℝ} (h : 0 < ρ) (s : ℝ) (z : Rim k q) :
    ∀ᶠ x : Full k q in 𝓝 (s,origin z), x ∈ (axes k q r).sector r →
      ∃ w : Domain k q (zone r ρ), coords w = project x := by
  filter_upwards [small_square h s z,open_nonzero.eventually_mem (center_nz s z)] with x hx hn hs
  exact ⟨((⟨_,normalizeV_norm hn.1⟩,⟨_,normalizeV_norm hn.2⟩),
    ⟨_,(zone_iff r ρ x).mpr ⟨hx,hs⟩⟩),rfl⟩

def SmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p : E) : Prop :=
  ∃ U, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U

theorem SmoothNear.atPoint {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (h : SmoothNear f p) :
    ContDiffAt ℝ ∞ f p := by
  obtain ⟨_,o,m,d⟩ := h
  exact d.contDiffAt (o.mem_nhds m)

section Lift
variable {X : Type u} [TopologicalSpace X] {P : Plots X} {r : Bool} {ρ σ : ℝ}
  {b : Domain k q (zone r ρ) → X} {c : Domain k q (zone r σ) → X}

def Represents (b : Domain k q (zone r ρ) → X) (c : Domain k q (zone r σ) → X)
    (F : Full k q → Full k q) (p : Full k q) : Prop :=
  ∀ᶠ x in 𝓝 p, x ∈ (axes k q r).sector r →
    ∃ w y, coords w = project x ∧ b w = c y ∧ F x = restore x (coords y)

theorem lift (hρ : 0 < ρ)
    (hb : openProduct (seamPlots k q _) P b) (hc : openProduct (seamPlots k q _) P c)
    (s : ℝ) (z : Rim k q) (hx : b (z,⟨0,zero_zone r hρ⟩) ∈ range c) :
    ∃ F, SmoothNear F (s,origin z) ∧ Represents b c F (s,origin z) := by
  obtain ⟨G,U,ou,mu,dg,ev⟩ := transition coords_emb hb hc _ hx
  have ht := (project_smooth.continuousOn.continuousAt
    (open_nonzero.mem_nhds (center_nz s z))).tendsto
  rw [project_center] at ht
  refine ⟨fun x => restore x (G (project x)),?_,?_⟩
  · exact ⟨_,project_smooth.continuousOn.isOpen_inter_preimage open_nonzero ou,
      ⟨center_nz s z,show project (s,origin z) ∈ U by rw [project_center]; exact mu⟩,
      restore_smooth (fun _ h => h.1)
        (dg.comp (project_smooth.mono inter_subset_left) (fun _ h => h.2))⟩
  · filter_upwards [project_mem r hρ s z,ht.eventually ev] with x h1 h2 hs
    obtain ⟨w,hw⟩ := h1 hs
    obtain ⟨y,hy,e⟩ := h2 w hw
    exact ⟨w,y,hw,e,congrArg (restore x) hy⟩


def originPt (r : Bool) {ρ : ℝ} (h : 0 < ρ) (z : Rim k q) :
    Domain k q (zone r ρ) := (z,⟨0,zero_zone r h⟩)

/-- Conditions on sharp coordinate changes. On the left half the last
coordinate is constrained only along the attaching wall. -/
structure Overlap (P : Plots X) (b : Domain k q (zone r ρ) → X)
    (c : Domain k q (zone r σ) → X) : Prop where
  src : 0 < ρ
  tgt : 0 < σ
  first : openProduct (seamPlots k q _) P b
  second : openProduct (seamPlots k q _) P c
  center : ∀ z, b (originPt r src z) = c (originPt r tgt z)
  face : ∃ ε : ℝ, 0 < ε ∧ ∀ w y, w.2.val ∈ square ε → b w = c y → (w.2.val.1 = 0 → y.2.val.1 = 0) ∧
    (r = true → w.2.val.2 = 0 → y.2.val.2 = 0) ∧
    (w.2.val.1 = 0 → 0 ≤ w.2.val.2 → 0 ≤ y.2.val.2)

variable {s : ℝ} {z : Rim k q} {F G : Full k q → Full k q}

theorem Represents.fixed (H : Overlap P b c) (h : Represents b c F (s,origin z)) :
    (axes k q r).Fixed F (s,origin z) := by
  filter_upwards [h,open_nonzero.eventually_mem (center_nz s z)] with x hx hn hu hv
  obtain ⟨w,y,hw,e,hy⟩ := hx ⟨hu.ge,fun _ => hv.ge⟩
  have h0 : x.2.2.2 = 0 := by
    apply Prod.ext
    · cases r <;> simpa using hu
    · exact hv
  have ew : w = originPt r H.src w.1 :=
    Prod.ext rfl (Subtype.ext ((congrArg (fun a : Ambient k q => a.2.2) hw).trans h0))
  have ey := H.second.1.injective (e.symm.trans ((congrArg b ew).trans (H.center w.1)))
  rw [hy,ey]
  have ec : coords (originPt r H.tgt w.1) = project x :=
    (show coords (originPt r H.src w.1) = project x from (congrArg coords ew).symm.trans hw)
  rw [ec,restore_project hn]

omit [TopologicalSpace X] in
theorem Represents.sector (h : Represents b c F (s,origin z)) :
    ∀ᶠ x in 𝓝 (s,origin z), x ∈ (axes k q r).sector r →
      F x ∈ (axes k q r).sector r := by
  filter_upwards [h] with x hx hs
  obtain ⟨w,y,_,_,hy⟩ := hx hs
  rw [hy]
  exact ((zone_iff r σ _).mp y.2.property).2

theorem Represents.faces (H : Overlap P b c) (h : Represents b c F (s,origin z)) :
    ∀ᶠ x in 𝓝 (s,origin z), x ∈ (axes k q r).sector r →
      ((axes k q r).u x = 0 → (axes k q r).u (F x) = 0) ∧
      (r = true → (axes k q r).v x = 0 → (axes k q r).v (F x) = 0) ∧
      ((axes k q r).u x = 0 → 0 ≤ (axes k q r).v x → 0 ≤ (axes k q r).v (F x)) := by
  obtain ⟨ε,hε,he⟩ := H.face
  filter_upwards [h,small_square hε s z] with x hx hm hs
  obtain ⟨w,y,hw,e,hy⟩ := hx hs
  have ew : w.2.val = x.2.2.2 := congrArg (fun a : Ambient k q => a.2.2) hw
  have ey : (F x).2.2.2 = y.2.val := congrArg (fun a : Full k q => a.2.2.2) hy
  have f := he _ _ (ew.symm ▸ hm) e
  rw [ew] at f
  cases r <;> simpa [ey] using f

theorem Represents.inverse (H : Overlap P b c) (h : Represents b c F (s,origin z))
    (g : Represents c b G (s,origin z)) (d : ContinuousAt F (s,origin z)) :
    ∀ᶠ x in 𝓝 (s,origin z), x ∈ (axes k q r).sector r → G (F x) = x := by
  have e := (h.fixed H).self_of_nhds (by simp [origin]) rfl
  have t := d.tendsto
  rw [e] at t
  filter_upwards [h,h.sector,t.eventually g,open_nonzero.eventually_mem (center_nz s z)]
    with x hx hs hg hn hi
  obtain ⟨w,y,hw,he,hy⟩ := hx hi
  obtain ⟨v,l,hv,eq,hl⟩ := hg (hs hi)
  have vy := coords_emb.injective (hv.trans ((congrArg project hy).trans (project_restore hn y)))
  subst v
  have wl := H.first.1.injective (he.trans eq)
  subst l
  rw [hl,hy,restore_twice,hw,restore_project hn]

theorem Represents.correct (H : Overlap P b c) (h : Represents b c F (s,origin z)) :
    Represents b c ((axes k q r).correct r F) (s,origin z) := by
  have eq := (axes k q r).correct_eq (F := F) (right := r) (p := (s,origin z))
    (by simp [origin]) rfl ((h.faces H).mono fun _ e h => ⟨(e h).1,(e h).2.1⟩)
  filter_upwards [eq,h] with x hx he hi
  obtain ⟨w,y,hw,e,hy⟩ := he hi
  exact ⟨w,y,hw,e,(hx hi).trans hy⟩

theorem smooth_correct (d : SmoothNear F (s,origin z)) (r : Bool) :
    SmoothNear ((axes k q r).correct r F) (s,origin z) := by
  let A := axes k q r
  let p := (s,origin z)
  let f := fun x => x - A.u x • A.a
  let g := fun x => x - A.v x • A.b
  obtain ⟨U,ho,hp,h⟩ := d
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have cg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  let V := U ∩ f ⁻¹' U ∩ g ⁻¹' U
  have m : p ∈ V := ⟨⟨hp,by simpa [f,p,A,origin] using hp⟩,by simpa [g,p,A,origin] using hp⟩
  have df : ContDiffOn ℝ ∞ (F ∘ f) V := h.comp cf.contDiffOn (fun _ hx => hx.1.2)
  have dg : ContDiffOn ℝ ∞ (F ∘ g) V := h.comp cg.contDiffOn (fun _ hx => hx.2)
  have dh : ContDiffOn ℝ ∞ F V := h.mono fun _ hx => hx.1.1
  refine ⟨V,(ho.inter (ho.preimage cf.continuous)).inter (ho.preimage cg.continuous),m,?_⟩
  change ContDiffOn ℝ ∞ (fun x => F x - A.u ((F ∘ f) x) • A.a -
    (if r then A.v ((F ∘ g) x) • A.b else 0)) V
  have du := (A.u.contDiff.comp_contDiffOn df).smul
    (contDiffOn_const (c := A.a))
  have dv := (A.v.contDiff.comp_contDiffOn dg).smul
    (contDiffOn_const (c := A.b))
  split_ifs
  · exact (dh.sub du).sub dv
  · exact (dh.sub du).sub contDiffOn_const


theorem Overlap.regular (H : Overlap P b c) (s : ℝ) (z : Rim k q) :
    ∃ F : Full k q → Full k q, SmoothNear F (s,origin z) ∧
      Represents b c F (s,origin z) ∧ (axes k q r).Faces r F (s,origin z) ∧
      (axes k q r).Regular (fderiv ℝ F (s,origin z)) := by
  let p := (s,origin z)
  let A := axes k q r
  have hp : A.u p = 0 := by simp [A,p,origin]
  have hq : A.v p = 0 := rfl
  obtain ⟨f,df,hf⟩ := lift H.src H.first H.second s z ⟨_,(H.center z).symm⟩
  obtain ⟨g,dg,hg⟩ := lift H.tgt H.second H.first s z ⟨_,H.center z⟩
  let F := A.correct r f
  have dF : SmoothNear F p := smooth_correct df r
  have hF : Represents b c F p := hf.correct H
  have fac : A.Faces r F p := A.correct_faces r f p
  have fix := hF.fixed H
  have ef := fix.self_of_nhds hp hq
  have d := (dF.atPoint.differentiableAt (by simp)).hasFDerivAt
  have inv := hF.inverse H hg d.continuousAt
  have surj := A.surjective d (G := g) (by
    rw [ef]; exact dg.atPoint.differentiableAt (by simp)) hp hq
    (inv.mono fun _ i u v => i ⟨u,fun _ => v⟩)
  refine ⟨F,dF,hF,fac,A.initial d surj hp hq fix ?_ ?_ (fac.mono fun _ h => h.1)⟩
  · have ta : Tendsto (fun t : ℝ => p + t • A.a) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p + t • A.a) by fun_prop).tendsto (0:ℝ)
    filter_upwards [(ta.eventually hF.sector).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hm
    have h : 0 ≤ t := le_of_lt hm
    have ha : p + t • A.a ∈ A.sector r :=
      ⟨by simp [hp,A.ua,h],fun _ => by simp [hq,A.va]⟩
    exact (ht ha).1
  · have tb : Tendsto (fun t : ℝ => p + t • A.b) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => p + t • A.b) by fun_prop).tendsto (0:ℝ)
    filter_upwards [(tb.eventually (hF.faces H)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hm
    have e : A.u (p + t • A.b) = 0 := by simp [hp,A.ub]
    have h : 0 ≤ A.v (p + t • A.b) := by simpa [hq,A.vb] using (show 0 ≤ t from le_of_lt hm)
    exact (ht ⟨e.ge,fun _ => h⟩).2.2 e h

end Lift

theorem overlap_right (T : Trace a C) (Z : Trace a D) :
    Overlap (r := true) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
      (handlePlots k q) T.step.glue.rounding.right Z.step.glue.rounding.right := by
  let A := T.step.glue.rounding
  let B := Z.step.glue.rounding
  refine ⟨A.pos.trans A.small,B.pos.trans B.small,A.rightProduct,B.rightProduct,?_,?_⟩
  · intro z
    exact (A.center _ rfl).trans (B.center (originPt true (B.pos.trans B.small) z) rfl).symm
  · refine ⟨1,one_pos,fun w y _ e => ?_⟩
    change A.right w = B.right y at e
    exact ⟨fun h => (B.rightWall y).mp (e ▸ (A.rightWall w).mpr h),
      fun _ h => (B.rightFree y).mp (e ▸ (A.rightFree w).mpr h),
      fun _ _ => y.2.property.2.2⟩

theorem overlap_left (T : Trace a C) (Z : Trace a D) :
    Overlap (r := false) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
      (charts Z.cylinder.smooth) (baseMap T Z ∘ T.step.glue.rounding.left)
      Z.step.glue.rounding.left := by
  let A := T.step.glue.rounding
  let B := Z.step.glue.rounding
  refine ⟨A.pos.trans A.small,B.pos.trans B.small,?_,B.leftProduct,?_,?_⟩
  · refine ⟨(baseMap T Z).isOpenEmbedding.comp A.leftProduct.1,?_⟩
    intro w m S f x e
    exact (A.leftProduct.2 _ m S f x e).trans
      ((baseChange T Z).smooth 0 _ m S (A.left ∘ f) x rfl)
  · intro z
    exact (congrArg (baseMap T Z) (centerLeft T z (zeroSquare T))).trans
      ((base_top T Z _).trans (centerLeft Z z (zeroSquare Z)).symm)
  · obtain ⟨ε,hε,_,hr⟩ := baseOverlap T Z
    refine ⟨ε,hε,?_⟩
    intro w y hm e
    change baseMap T Z (A.left w) = B.left y at e
    refine ⟨fun h => (B.leftFace y).mp (e ▸ (baseTransport T Z).boundaryPres
      (A.left w) |>.mp ((A.leftFace w).mpr h)),fun h => Bool.noConfusion h,?_⟩
    intro hu hv
    let b : Rim k q × quadrant A.radius :=
      (w.1,⟨w.2.val,w.2.property.1,hu.le,hv⟩)
    obtain ⟨v,ev⟩ := hr b hm
    have hy := (base_common T Z w b y v e ev.symm ⟨rfl,rfl⟩).2
    exact hy.symm ▸ v.2.property.2.2


section Mixed
variable {r : Bool} {s : ℝ} {z : Rim k q} {F : Full k q → Full k q} {τ : Full k q → ℝ}

theorem SmoothNear.eventually {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {p : E} (h : SmoothNear f p) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x := by
  obtain ⟨U,o,m,d⟩ := h
  exact (o.eventually_mem m).mono fun _ h => d.contDiffAt (o.mem_nhds h)

theorem smoothNear_of_eventually {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {p : E}
    (h : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) : SmoothNear f p := by
  obtain ⟨U,a,b,c⟩ := mem_nhds_iff.mp h
  exact ⟨U,b,c,fun _ h => (show ContDiffAt ℝ ∞ f _ from a h).contDiffWithinAt⟩

def mixed (F : Full k q → Full k q) (τ : Full k q → ℝ) (x : Full k q) : Full k q :=
  restore x (normalizeV (blend (τ x) (F x).2.1 x.2.1),
    normalizeV (blend (τ x) (F x).2.2.1 x.2.2.1),blend (τ x) (F x).2.2.2 x.2.2.2)

theorem blend_self {E : Type} [AddCommGroup E] [Module ℝ E] (t : ℝ) (x : E) :
    blend t x x = x := by simp [blend,← add_smul]

theorem mixed_fixed (h : (axes k q r).Fixed F (s,origin z)) (τ : Full k q → ℝ) :
    (axes k q r).Fixed (mixed F τ) (s,origin z) := by
  filter_upwards [h,open_nonzero.eventually_mem (center_nz s z)] with x hx hn hu hv
  unfold mixed
  rw [hx hu hv,blend_self,blend_self,blend_self]
  exact restore_project hn

theorem mixed_nonzero (h : F (s,origin z) = (s,origin z))
    (dc : ContinuousAt F (s,origin z)) (dt : ContinuousAt τ (s,origin z)) :
    ∀ᶠ x in 𝓝 (s,origin z), blend (τ x) (F x).2.1 x.2.1 ≠ 0 ∧
      blend (τ x) (F x).2.2.1 x.2.2.1 ≠ 0 := by
  have ca : ContinuousAt (fun x => blend (τ x) (F x).2.1 x.2.1) (s,origin z) := by
    unfold blend
    fun_prop
  have cb : ContinuousAt (fun x => blend (τ x) (F x).2.2.1 x.2.2.1) (s,origin z) := by
    unfold blend
    fun_prop
  exact (ca.eventually_ne (by rw [h,blend_self]; exact (center_nz s z).1)).and
    (cb.eventually_ne (by rw [h,blend_self]; exact (center_nz s z).2))

theorem mixed_smooth (h : F (s,origin z) = (s,origin z))
    (d : SmoothNear F (s,origin z)) (dt : SmoothNear τ (s,origin z)) :
    SmoothNear (mixed F τ) (s,origin z) := by
  apply smoothNear_of_eventually
  filter_upwards [d.eventually,dt.eventually,open_nonzero.eventually_mem (center_nz s z),
    mixed_nonzero h d.atPoint.continuousAt dt.atPoint.continuousAt] with x df dg hn hb
  have da : ContDiffAt ℝ ∞ (fun x => blend (τ x) (F x).2.1 x.2.1) x := by
    unfold blend; fun_prop
  have db : ContDiffAt ℝ ∞ (fun x => blend (τ x) (F x).2.2.1 x.2.2.1) x := by
    unfold blend; fun_prop
  have a : ContDiffAt ℝ ∞ (fun x : Full k q => x.2.1) x := by fun_prop
  have b : ContDiffAt ℝ ∞ (fun x : Full k q => x.2.2.1) x := by fun_prop
  refine contDiffAt_fst.prodMk (((a.norm ℝ hn.1).smul
    (((da.norm ℝ hb.1).inv (norm_ne_zero_iff.mpr hb.1)).smul da)).prodMk
    (((b.norm ℝ hn.2).smul
      (((db.norm ℝ hb.2).inv (norm_ne_zero_iff.mpr hb.2)).smul db)).prodMk ?_))
  unfold blend
  fun_prop

theorem mixed_regular (h : (axes k q r).Fixed F (s,origin z))
    (d : SmoothNear F (s,origin z)) (dt : SmoothNear τ (s,origin z))
    (ht : τ (s,origin z) ∈ unitInterval)
    (hd : (axes k q r).Regular (fderiv ℝ F (s,origin z))) :
    (axes k q r).Regular (fderiv ℝ (mixed F τ) (s,origin z)) := by
  have hu : (axes k q r).u (s,origin z) = 0 := by simp [origin]
  have hv : (axes k q r).v (s,origin z) = 0 := rfl
  have e := h.self_of_nhds hu hv
  have dg := mixed_smooth e d dt
  refine (axes k q r).interpolated (d.atPoint.differentiableAt (by simp)).hasFDerivAt
    (dg.atPoint.differentiableAt (by simp)).hasFDerivAt (dt.atPoint.differentiableAt (by simp))
    ht hd hu hv e (mixed_fixed h τ) ?_ ?_
  · filter_upwards with y
    cases r <;> simp [mixed,restore,blend]; ring
  · filter_upwards with y
    simp [mixed,restore,blend]

theorem mixed_faces (h : (axes k q r).Faces r F (s,origin z)) (τ : Full k q → ℝ) :
    (axes k q r).Faces r (mixed F τ) (s,origin z) := by
  filter_upwards [h] with x hx
  constructor
  · intro hu
    have e := hx.1 hu
    cases r <;> simp at hu e <;> simp [mixed,restore,blend,hu,e]
  · intro r hv
    have e := hx.2 r hv
    simp at hv e
    simp [mixed,restore,blend,hv,e]


theorem project_coords {S : Set Plane} (s : ℝ) (p : Domain k q S) :
    project (s,coords p) = coords p :=
  Prod.ext (normalizeV_unit p.1.1.property) (Prod.ext (normalizeV_unit p.1.2.property) rfl)

theorem restore_coords {S : Set Plane} (s : ℝ) (p : Domain k q S) (v : Ambient k q) :
    restore (s,coords p) v = (s,v) := by
  simp [restore,coords,p.1.1.property,p.1.2.property]

def UnitRadii (x : Full k q) := ‖x.2.1‖ = 1 ∧ ‖x.2.2.1‖ = 1

theorem coords_range (r : Bool) (ρ : ℝ) (x : Full k q) :
    x.2 ∈ range (@coords k q (zone r ρ)) ↔
      UnitRadii x ∧ x.2.2.2 ∈ square ρ ∧ x ∈ (axes k q r).sector r := by
  rw [← zone_iff]
  constructor
  · rintro ⟨w,hw⟩
    unfold UnitRadii
    rw [← hw]
    exact ⟨⟨w.1.1.property,w.1.2.property⟩,w.2.property⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨((⟨_,h1⟩,⟨_,h2⟩),⟨_,h3⟩),rfl⟩

theorem mixed_unit (x : Full k q)
    (ha : blend (τ x) (F x).2.1 x.2.1 ≠ 0)
    (hb : blend (τ x) (F x).2.2.1 x.2.2.1 ≠ 0) :
    UnitRadii (mixed F τ x) ↔ UnitRadii x := by
  simp only [mixed,restore,UnitRadii,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    normalizeV_norm ha,normalizeV_norm hb,mul_one]

theorem sphereBlend_val (t : ℝ) (x y : HandleData.Sphere k)
    (h : blend t x.val y.val ≠ 0) :
    (sphereBlend t x y).val = normalizeV (blend t x.val y.val) := by
  simp [sphereBlend,h]

variable {X : Type u} [TopologicalSpace X] {P : Plots X} {ρ σ : ℝ}
  {b : Domain k q (zone r ρ) → X} {c : Domain k q (zone r σ) → X}

def motion (b : Domain k q (zone r ρ) → X) (c : Domain k q (zone r σ) → X)
    (t : ℝ) (p : Domain k q (zone r ρ)) :=
  interpolate c t (b p) p.1 p.2.val

theorem mixed_agrees (H : Overlap P b c) (h : Represents b c F (s,origin z))
    (dc : ContinuousAt F (s,origin z)) (dt : ContinuousAt τ (s,origin z)) :
    ∀ᶠ x in 𝓝 (s,origin z), x ∈ (axes k q r).sector r →
      (mixed F τ x).2.2.2 ∈ zone r σ →
      ∀ w, x.2 = coords w → ∃ y, (mixed F τ x).2 = coords y ∧ motion b c (τ x) w = c y := by
  have e := (h.fixed H).self_of_nhds (by simp [origin]) rfl
  filter_upwards [h,mixed_nonzero e dc dt] with x hx hn hs hm w hw
  obtain ⟨p,y,hp,hy,hf⟩ := hx hs
  obtain ⟨t,v⟩ := x
  change v = coords w at hw
  subst v
  rw [project_coords] at hp
  have pw : p = w := coords_emb.injective hp
  subst p
  rw [restore_coords] at hf
  unfold mixed at hm ⊢
  rw [restore_coords,hf] at hm ⊢
  rw [hf] at hn
  have m : blend (τ (t,coords w)) y.2.val w.2.val ∈ zone r σ := hm
  refine ⟨(rimBlend (τ (t,coords w)) y.1 w.1,⟨_,m⟩),?_,
    interpolate_apply H.second.1.injective _ _ _ _ y hy.symm m⟩
  exact Prod.ext (sphereBlend_val _ y.1.1 w.1.1 hn.1).symm
    (Prod.ext (sphereBlend_val _ y.1.2 w.1.2 hn.2).symm rfl)

/-- Realization in full coordinates. Range reflection allows the ambient
inverse to be restricted to the original product with spheres and faces. -/
structure ModelAt (c : Domain k q (zone r σ) → X) (ρ : ℝ)
    (f : ℝ → Domain k q (zone r ρ) → X) (G : Full k q → Full k q) (p : Full k q) : Prop where
  smooth : SmoothNear G p
  inj : Function.Injective (fderiv ℝ G p)
  time : ∀ x, (G x).1 = x.1
  valid : ∀ᶠ x in 𝓝 p,
    ((G x).2 ∈ range (@coords k q (zone r σ)) ↔ x.2 ∈ range (@coords k q (zone r ρ))) ∧
    ∀ w, x.2 = coords w → ∃ y, (G x).2 = coords y ∧ f x.1 w = c y

theorem Overlap.model (H : Overlap P b c) (hs : s ∈ unitInterval) (z : Rim k q) :
    ∃ G, ModelAt c ρ (motion b c) G (s,origin z) := by
  obtain ⟨f,d,h,fac,hd⟩ := H.regular s z
  let A := axes k q r
  let p := (s,origin z)
  have hu : A.u p = 0 := by simp [A,p,origin]
  have hv : A.v p = 0 := rfl
  have hf := h.fixed H
  have e := hf.self_of_nhds hu hv
  have dt : SmoothNear Prod.fst p := ⟨univ,isOpen_univ,mem_univ _,contDiffOn_fst⟩
  let G := mixed f Prod.fst
  have dg : SmoothNear G p := mixed_smooth e d dt
  have reg := mixed_regular hf d dt hs hd
  have fix := mixed_fixed hf (@Prod.fst ℝ (Ambient k q))
  have eg := fix.self_of_nhds hu hv
  have tc : Tendsto G (𝓝 p) (𝓝 p) := by
    have t := dg.atPoint.continuousAt.tendsto
    rwa [show G p = p from eg] at t
  have sign := A.signs hu hv fix (dg.atPoint.hasStrictFDerivAt (by simp)) reg
    (mixed_faces fac _)
  refine ⟨G,dg,reg.inj,fun _ => rfl,?_⟩
  filter_upwards [sign,small_square H.src s z,tc.eventually (small_square H.tgt s z),
    mixed_nonzero e d.atPoint.continuousAt continuousAt_fst,
    mixed_agrees H h d.atPoint.continuousAt continuousAt_fst] with x sx ax bx hn eq
  have sc : G x ∈ A.sector r ↔ x ∈ A.sector r :=
    and_congr sx.1.1 (forall_congr' fun hr => (sx.2 (.inl hr)).1)
  constructor
  · rw [coords_range,coords_range, and_iff_right bx,and_iff_right ax]
    exact and_congr (mixed_unit x hn.1 hn.2) sc
  · intro w hw
    have a := ((coords_range r ρ x).mp ⟨w,hw.symm⟩).2.2
    exact eq a ((zone_iff r σ (G x)).mpr ⟨bx,sc.mpr a⟩) w hw

variable {f : ℝ → Domain k q (zone r ρ) → X} {G : Full k q → Full k q} {p : Full k q}

omit [TopologicalSpace X] in
theorem ModelAt.near (h : ModelAt c ρ f G p) : ∀ᶠ x in 𝓝 p, ModelAt c ρ f G x := by
  obtain ⟨U,ho,hp,d⟩ := h.smooth
  let D := fderiv ℝ G p
  have hb : Function.Bijective D :=
    ⟨h.inj,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp h.inj⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have ev : ∀ᶠ x in 𝓝 p, fderiv ℝ G x ∈
      range (fun l : Full k q ≃L[ℝ] Full k q => (l : Full k q →L[ℝ] Full k q)) :=
    ((d.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt
      (ho.mem_nhds hp)).eventually (ContinuousLinearEquiv.isOpen.eventually_mem ⟨e,rfl⟩)
  filter_upwards [ev,ho.eventually_mem hp,eventually_eventually_nhds.mpr h.valid]
    with x hx hm hv
  obtain ⟨l,el⟩ := hx
  exact ⟨⟨U,ho,hm,d⟩,by rw [← el]; exact l.injective,h.time,hv⟩

theorem sameSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : ℝ × E → ℝ × E} {x : E}
    (d : DifferentiableAt ℝ F (s,x)) (g : DifferentiableAt ℝ H (s,x))
    (hi : Function.Injective (fderiv ℝ F (s,x))) (ht : ∀ y, (H y).1 = y.1)
    (he : ∀ y, H (s,y) = F (s,y)) : Function.Injective (fderiv ℝ H (s,x)) := by
  have de := g.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
  have df := d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
  have eq := de.unique (df.congr_of_eventuallyEq (Eventually.of_forall he))
  have dh := hasFDerivAt_fst.comp (s,x) g.hasFDerivAt
  have et := dh.unique (hasFDerivAt_fst.congr_of_eventuallyEq (Eventually.of_forall ht))
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,y⟩ hy
  have ha : a = 0 := by
    have h1 : (fderiv ℝ H (s,x) (a,y)).1 = a := DFunLike.congr_fun et (a,y)
    rw [hy] at h1
    exact h1.symm
  subst a
  have ey : fderiv ℝ H (s,x) (0,y) = fderiv ℝ F (s,x) (0,y) := DFunLike.congr_fun eq y
  exact hi (ey.symm.trans (hy.trans (map_zero _).symm))

omit [TopologicalSpace X] in
theorem ModelAt.reparam {y₀ : Ambient k q} (h : ModelAt c ρ f G (s,y₀)) (dt : SmoothNear τ (s,y₀))
    (ht : ∀ y, τ (s,y) = s) :
    ModelAt c ρ (fun t w => f (τ (t,coords w)) w)
      (fun x => (x.1,(G (τ x,x.2)).2)) (s,y₀) := by
  let j := fun x : Full k q => (τ x,x.2)
  have ej : j (s,y₀) = (s,y₀) := Prod.ext (ht _) rfl
  have tend : Tendsto j (𝓝 (s,y₀)) (𝓝 (s,y₀)) := by
    have hj : ContinuousAt j (s,y₀) := dt.atPoint.continuousAt.prodMk continuousAt_snd
    simpa only [ej] using hj.tendsto
  have d : SmoothNear (fun x => (x.1,(G (j x)).2)) (s,y₀) := by
    apply smoothNear_of_eventually
    filter_upwards [dt.eventually,tend.eventually h.smooth.eventually] with x d1 d2
    exact contDiffAt_fst.prodMk ((d2.comp x (f := j) (d1.prodMk contDiffAt_snd)).snd)
  refine ⟨d,sameSlice (h.smooth.atPoint.differentiableAt (by simp))
    (d.atPoint.differentiableAt (by simp)) h.inj (fun _ => rfl) ?_,fun _ => rfl,?_⟩
  · intro y
    exact Prod.ext (h.time (s,y)).symm (congrArg (fun x => (G x).2) (Prod.ext (ht _) rfl))
  filter_upwards [tend.eventually h.valid] with x hx
  refine ⟨hx.1,fun w hw => ?_⟩
  rw [← hw]
  exact hx.2 w hw


def pack {S : Set Plane} (x : ℝ × Domain k q S) : Full k q := (x.1,coords x.2)

theorem pack_emb {S : Set Plane} : IsEmbedding (@pack k q S) :=
  IsEmbedding.id.prodMap coords_emb

theorem mem_pack {S : Set Plane} (x : Full k q) :
    x ∈ range (@pack k q S) ↔ x.2 ∈ range (@coords k q S) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact mem_range_self w.2
  · rintro ⟨w,h⟩
    exact ⟨(x.1,w),Prod.ext rfl h⟩

def track {Y Z : Type*} (f : ℝ → Y → Z) (w : ℝ × Y) := (w.1,f w.1 w.2)

variable {w : ℝ × Domain k q (zone r ρ)}

theorem ModelAt.chart (h : ModelAt c ρ f G (pack w)) (_hc : IsOpenEmbedding c) :
    ∃ (j : OpenPartialHomeomorph (Full k q) (Full k q))
      (a : ℝ × Domain k q (zone r ρ) → ℝ × Domain k q (zone r σ)),
      pack w ∈ j.source ∧ ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
      j.IsImage (range (@pack k q (zone r ρ))) (range (@pack k q (zone r σ))) ∧
      (∀ᶠ y in 𝓝 w, pack (a y) = j (pack y) ∧ track f y = Prod.map id c (a y)) := by
  obtain ⟨U,o,m,d⟩ := h.smooth
  obtain ⟨J,hJ,eJ,dJ⟩ := smoothInverse o d m h.inj
  obtain ⟨V,hv,ov,mv⟩ := mem_nhds_iff.mp h.valid
  let j := J.restrOpen (U ∩ V) (o.inter ov)
  have ej : (j : Full k q → Full k q) = G := eJ
  have localEq : ∀ᶠ y in 𝓝 w, ∃ z : ℝ × Domain k q (zone r σ),
      pack z = j (pack y) ∧ track f y = Prod.map id c z := by
    filter_upwards [pack_emb.continuous.continuousAt.eventually h.valid] with y hy
    obtain ⟨z,hz,hf⟩ := hy.2 y.2 rfl
    rw [ej]
    exact ⟨(y.1,z),Prod.ext (h.time (pack y)).symm hz.symm,Prod.ext rfl hf⟩
  obtain ⟨z,hz⟩ := localEq.self_of_nhds
  let : Nonempty (ℝ × Domain k q (zone r σ)) := ⟨z⟩
  let a := fun y : ℝ × Domain k q (zone r ρ) => Function.invFun (@pack k q (zone r σ)) (j (pack y))
  refine ⟨j,a,⟨hJ,m,mv⟩,?_,dJ.mono (fun _ h => h.1),?_,?_⟩
  · rw [ej]
    exact d.mono (fun _ h => h.2.1)
  · intro x hx
    rw [mem_pack,mem_pack,ej]
    exact (hv hx.2.2).1
  · filter_upwards [localEq] with y hy
    obtain ⟨l,hl,he⟩ := hy
    have eq : a y = l := by
      unfold a
      rw [← hl,Function.leftInverse_invFun pack_emb.injective l]
    exact eq.symm ▸ And.intro hl he

theorem ModelAt.topological (h : ModelAt c ρ f G (pack w)) (hc : IsOpenEmbedding c) :
    map (track f) (𝓝 w) = 𝓝 (track f w) ∧ ∃ V ∈ 𝓝 w, InjOn (track f) V := by
  obtain ⟨j,a,hj,_,_,im,eq⟩ := h.chart hc
  have emb : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) c) :=
    IsOpenEmbedding.id.prodMap hc
  have ma : map a (𝓝 w) = 𝓝 (a w) := by
    apply map_injective pack_emb.injective
    rw [map_map,Filter.map_congr (show pack ∘ a =ᶠ[𝓝 w] j ∘ pack from
      eq.mono fun _ h => h.1),← map_map,pack_emb.map_nhds_eq,im.map_nhdsWithin_eq hj,
      pack_emb.map_nhds_eq,eq.self_of_nhds.1]
  constructor
  · rw [Filter.map_congr (show track f =ᶠ[𝓝 w] Prod.map id c ∘ a from eq.mono fun _ h => h.2),
      ← map_map,ma,emb.map_nhds_eq,eq.self_of_nhds.2]
  · have ev : ∀ᶠ y in 𝓝 w, pack y ∈ j.source ∧ pack (a y) = j (pack y) ∧
        track f y = Prod.map id c (a y) :=
      (pack_emb.continuous.continuousAt.eventually (j.open_source.eventually_mem hj)).and eq
    refine ⟨_,ev,?_⟩
    intro x hx y hy e
    have ea : a x = a y := emb.injective (hx.2.2.symm.trans (e.trans hy.2.2))
    exact pack_emb.injective (j.injOn hx.1 hy.1
      (hx.2.1.symm.trans ((congrArg pack ea).trans hy.2.1)))


section Tests
variable {m : ℕ} {S : Set (Euclidean m)} {x : S}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ambient_congr {Y Z : Type*} {i : Y → E} {j : Z → E}
    {p : S → Y} {v : S → Z} (h : ambient i S p x)
    (e : i ∘ p =ᶠ[𝓝 x] j ∘ v) : ambient j S v x := by
  obtain ⟨U,o,a,g,d,b⟩ := h
  exact ⟨U,o,a,g,d,b.trans e⟩

theorem ambient_cont {Y : Type*} [TopologicalSpace Y] {i : Y → E} {p : S → Y}
    (hi : IsEmbedding i) (h : ambient i S p x) : ContinuousAt p x := by
  obtain ⟨U,o,a,g,d,b⟩ := h
  apply hi.continuousAt_iff.mpr
  exact ((d.continuousOn.continuousAt (o.mem_nhds a)).comp
    continuous_subtype_val.continuousAt).congr b

theorem ambient_pair {Y Z : Type*} {i : Y → E} {j : Z → F}
    {p : S → Y} {v : S → Z} (h : ambient i S p x) (g : ambient j S v x) :
    ambient id S (fun y => (i (p y),j (v y))) x := by
  obtain ⟨U,o,a,f,d,b⟩ := h
  obtain ⟨V,m,c,l,e,k⟩ := g
  refine ⟨_,o.inter m,⟨a,c⟩,_,(d.mono inter_subset_left).prodMk (e.mono inter_subset_right),?_⟩
  filter_upwards [b,k] with y hy hy'
  exact Prod.ext hy hy'

theorem ambient_chart {i : OpenPartialHomeomorph E E}
    (d : ContDiffOn ℝ ∞ i i.source) (e : ContDiffOn ℝ ∞ i.symm i.target)
    {p v : S → E} (a : p x ∈ i.source) (c : ContinuousAt p x)
    (h : v =ᶠ[𝓝 x] i ∘ p) :
    ambient id S p x ↔ ambient id S v x := by
  constructor
  · intro hp
    exact ambient_congr (ambient_comp hp i.open_source a d) h.symm
  · intro hv
    have b : v x ∈ i.target := h.eq_of_nhds.symm ▸ i.map_source a
    apply ambient_congr (ambient_comp hv i.open_target b e)
    filter_upwards [h,c.eventually (i.open_source.eventually_mem a)] with y hy hm
    exact (congrArg i.symm hy).trans (i.left_inv hm)

end Tests

def LocalPlots {Y : Type*} [TopologicalSpace Y] (Q : Plots Y) : Prop :=
  ∀ {m : ℕ} {S : Set (Euclidean m)} {p v : S → Y} {x : S},
    Q S p x → p =ᶠ[𝓝 x] v → Q S v x

theorem localAmbient {Y : Type*} [TopologicalSpace Y] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Y → E) : LocalPlots (ambient i) :=
  fun h e => ambient_congr h (e.fun_comp _)

theorem localCharts {n : ℕ} (B : Body.{u} n) : LocalPlots (charts B.smooth) := by
  intro m S p v x h e
  refine ⟨h.1.congr e,fun l hl hv => ?_⟩
  exact ambient_congr (h.2 l hl (e.eq_of_nhds.symm ▸ hv)) (e.fun_comp _)

theorem ModelAt.plots (h : ModelAt c ρ f G (pack w)) (loc : LocalPlots P)
    (hc : openProduct (seamPlots k q _) P c)
    {m : ℕ} {S : Set (Euclidean m)} {x : S} (t : S → ℝ)
    (v : S → Domain k q (zone r ρ)) (hw : (t x,v x) = w)
    (ht : ambient id S t x) (cv : ContinuousAt v x) :
    seamPlots k q _ S v x ↔ P S (fun y => f (t y) (v y)) x := by
  subst w
  obtain ⟨j,a,hj,dj,di,_,eq⟩ := h.chart hc.1
  let l := fun y => (t y,v y)
  let g := fun y => (a (l y)).2
  have cl : ContinuousAt l x := (ambient_cont IsEmbedding.id ht).prodMk cv
  have ev := cl.eventually eq
  have ef : (fun y => f (t y) (v y)) =ᶠ[𝓝 x] c ∘ g :=
    ev.mono fun _ he => congrArg Prod.snd he.2
  have e : (fun y => (t y,coords (g y))) =ᶠ[𝓝 x] j ∘ (pack ∘ l) := by
    filter_upwards [ev] with y hy
    have htime := congrArg Prod.fst hy.2
    exact (show (t y,coords (g y)) = pack (a (l y)) from
      Prod.ext htime rfl).trans hy.1
  have m := ambient_chart dj di hj (pack_emb.continuous.continuousAt.comp cl) e
  constructor
  · intro h
    have hv := m.mp (ambient_pair ht (show ambient coords S v x from h))
    have hg : seamPlots k q _ S g x :=
      ambient_comp hv isOpen_univ (mem_univ _) contDiff_snd.contDiffOn
    exact loc ((hc.2 _ _ _ g x rfl).mp hg) ef.symm
  · intro h'
    have hg : ambient coords S g x := (hc.2 _ _ _ g x rfl).mpr (loc h' ef)
    have hv := m.mpr (ambient_pair ht hg)
    exact ambient_comp hv isOpen_univ (mem_univ _) contDiff_snd.contDiffOn


theorem ModelAt.slice {w₀ : Domain k q (zone r ρ)} (h : ModelAt c ρ f G (pack (s,w₀))) (hc : IsOpenEmbedding c) :
    map (f s) (𝓝 w₀) = 𝓝 (f s w₀) ∧ ∃ V ∈ 𝓝 w₀, InjOn (f s) V := by
  obtain ⟨hm,V,hV,hi⟩ := h.topological hc
  have ct : ContinuousAt (track f) (s,w₀) := hm.le
  have cs : ContinuousAt (f s) w₀ := ct.snd.comp (f := Prod.mk s)
    (continuousAt_const.prodMk continuousAt_id)
  refine ⟨le_antisymm cs ?_,_,(continuous_const.prodMk continuous_id).continuousAt
    (x := w₀) hV,?_⟩
  · intro U hu
    have hv : Prod.snd ⁻¹' (f s ⁻¹' U) ∈ 𝓝 (s,w₀) := continuousAt_snd hu
    have he := image_mem_map (m := track f) hv
    rw [hm] at he
    have eb : Prod.mk s ⁻¹' (track f '' (Prod.snd ⁻¹' (f s ⁻¹' U))) ∈ 𝓝 (f s w₀) :=
      (show ContinuousAt (Prod.mk s) (f s w₀) from continuousAt_const.prodMk continuousAt_id) he
    apply mem_of_superset eb
    rintro y ⟨⟨t,x⟩,hx,hxy⟩
    obtain ⟨rfl,rfl⟩ : t = s ∧ f t x = y := Prod.mk.inj hxy
    exact hx
  · intro x hx y hy e
    exact congrArg Prod.snd (hi hx hy (Prod.ext rfl e))

def HasModel (c : Domain k q (zone r σ) → X)
    (f : ℝ → Domain k q (zone r ρ) → X) (s : ℝ) (w : Domain k q (zone r ρ)) :=
  ∃ G, ModelAt c ρ f G (pack (s,w))

theorem Overlap.uniform [T2Space X] (H : Overlap P b c) (hs : s ∈ unitInterval) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (motion b c s) {w | w.2.val ∈ square δ} ∧
      ∀ w, w.2.val ∈ square δ → HasModel c (motion b c) s w := by
  let D := Domain k q (zone r ρ)
  let K := range (originPt (k := k) (q := q) r H.src)
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  have ck : IsCompact K := isCompact_range (continuous_id.prodMk continuous_const)
  have center (z : Rim k q) : motion b c s (originPt r H.src z) = c (originPt r H.tgt z) := by
    change interpolate c s (b (originPt r H.src z)) z 0 = _
    rw [H.center]
    exact interpolate_fixed H.second.1.injective s z _
  have inj : InjOn (motion b c s) K := by
    rintro _ ⟨z,rfl⟩ _ ⟨y,rfl⟩ e
    rw [center,center] at e
    exact congrArg (originPt r H.src) (congrArg Prod.fst (H.second.1.injective e))
  have model : ∀ w ∈ K, HasModel c (motion b c) s w := by
    rintro _ ⟨z,rfl⟩
    exact H.model hs z
  have reg (w) (hw : w ∈ K) := (model w hw).choose_spec.slice (s := s) (w₀ := w) H.second.1
  obtain ⟨V,o,m,i⟩ := inj.exists_isOpen_superset ck
    (fun w hw => (reg w hw).1.le) (fun w hw => (reg w hw).2)
  let A := {w | HasModel c (motion b c) s w}
  have openA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨G,hG⟩
    have ct : ContinuousAt (fun w : D => pack (s,w)) w :=
      pack_emb.continuous.continuousAt.comp (f := Prod.mk s)
        (continuousAt_const.prodMk continuousAt_id)
    exact (ct.eventually hG.near).mono fun _ hx => ⟨G,hx⟩
  obtain ⟨δ,d,e⟩ := uniformSquare (zero_zone r H.src) (o.inter openA)
    (fun z => ⟨m (mem_range_self z),model _ (mem_range_self z)⟩)
  exact ⟨δ,d,i.mono (fun w hw => (e w hw).1),fun w hw => (e w hw).2⟩


end Mixed

/-- A local homeomorphism test and the plot equivalence on continuous germs. -/
structure Test {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (P : Plots Y) (Q : Plots Z) (f : ℝ → Y → Z) (w : ℝ × Y) : Prop where
  map_eq : map (track f) (𝓝 w) = 𝓝 (track f w)
  inj : ∃ V ∈ 𝓝 w, InjOn (track f) V
  plots : ∀ {m : ℕ} {S : Set (Euclidean m)} {x : S} (t : S → ℝ)
    (v : S → Y), (t x,v x) = w → ambient id S t x → ContinuousAt v x →
    (P S v x ↔ Q S (fun y => f (t y) (v y)) x)

section Global
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {P : Plots X} {s : ℝ} {g : ℝ → X → X}

def Detects (P : Plots X) := ∀ {m : ℕ} {S : Set (Euclidean m)} {v : S → X} {x : S},
    P S v x → ContinuousAt v x

theorem step_of_tests (hp : Detects P) (hs : ∀ x, g s x = x)
    (he : ∀ x, ∀ᶠ w in 𝓝 (s,x), Test P P g w) : LocalStep P g s := by
  have dummy : LocalStep (fun _ _ _ => True) g s := by
    refine ⟨hs,fun x => ⟨(he x).self_of_nhds.inj,?_⟩⟩
    have eq : track g (s,x) = (s,x) := Prod.ext rfl (hs x)
    have full : range (track g) ∈ 𝓝 (s,x) := by
      have m := image_mem_map (m := track g) (show univ ∈ 𝓝 (s,x) from univ_mem)
      rwa [(he x).self_of_nhds.map_eq,eq,image_univ] at m
    filter_upwards [he x,full] with p ht hm
    obtain ⟨⟨t,y⟩,rfl⟩ := hm
    exact ⟨ht.map_eq.le,⟨y,rfl⟩,fun _ _ _ _ _ => Iff.rfl⟩
  refine ⟨hs,fun x => ⟨(he x).self_of_nhds.inj,?_⟩⟩
  have inj : ∀ᶠ u in 𝓝 s, Function.Injective (g u) :=
    dummy.uniform.mono fun _ h => h.1.1
  filter_upwards [he x,(dummy.2 x).2,continuousAt_fst.eventually
    (eventually_eventually_nhds.mpr inj)] with p ht hd hi
  refine ⟨hd.1,hd.2.1,?_⟩
  intro m S v t y e hτ
  subst p
  have ct := ambient_cont IsEmbedding.id hτ
  constructor
  · intro h
    exact (ht.plots t v rfl hτ (hp h)).mp h
  · intro h
    have cg : ContinuousAt (fun z => track g (t z,v z)) y := ct.prodMk (hp h)
    have cv : ContinuousAt v y := by
      intro U hu
      have m := image_mem_map (m := track g)
        (show Prod.snd ⁻¹' U ∈ 𝓝 (t y,v y) from continuousAt_snd hu)
      rw [ht.map_eq] at m
      change ∀ᶠ z in 𝓝 y, v z ∈ U
      filter_upwards [cg m,ct.eventually hi] with z hz iz
      obtain ⟨⟨a,b⟩,hb,eq⟩ := hz
      obtain ⟨ea,eb⟩ : a = t z ∧ g a b = g (t z) (v z) := Prod.mk.inj eq
      subst a
      exact (iz eb) ▸ (show b ∈ U from hb)
    exact (ht.plots t v rfl hτ cv).mpr h
end Global


section Transfer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Plots X} {Q : Plots Y} {s : ℝ} {w : Y} {e : Y → X}
  {g : ℝ → X → X} {f : ℝ → Y → X}

theorem transfer (loc : LocalPlots P)
    (he : map e (𝓝 w) = 𝓝 (e w)) (hi : ∃ V ∈ 𝓝 w, InjOn e V)
    (hp : ∀ {m : ℕ} {S : Set (Euclidean m)} {x : S} (v : S → Y), v x = w →
      ContinuousAt v x → (Q S v x ↔ P S (e ∘ v) x))
    (hf : Test Q P f (s,w)) (eq : ∀ᶠ z in 𝓝 (s,w), g z.1 (e z.2) = f z.1 z.2) :
    Test P P g (s,e w) := by
  let l := Prod.map (id : ℝ → ℝ) e
  have ml : map l (𝓝 (s,w)) = 𝓝 (s,e w) := by
    rw [nhds_prod_eq,nhds_prod_eq,← prod_map_map_eq',map_id,he]
  have ee : track g ∘ l =ᶠ[𝓝 (s,w)] track f := eq.mono fun _ h => Prod.ext rfl h
  refine ⟨?_,?_,?_⟩
  · rw [← ml,map_map,map_congr ee,hf.map_eq]
    exact congrArg nhds ee.eq_of_nhds.symm
  · obtain ⟨V,hV,inj⟩ := hf.inj
    have h := image_mem_map (m := l) (inter_mem hV ee)
    rw [ml] at h
    refine ⟨_,h,?_⟩
    rintro _ ⟨a,⟨ha,ea⟩,rfl⟩ _ ⟨b,⟨hb,eb⟩,rfl⟩ E
    exact congrArg l (inj ha hb (ea.symm.trans (E.trans eb)))
  intro m S x t v h ht cv
  obtain ⟨a,b⟩ := Prod.mk.inj h
  subst s
  obtain ⟨V,hV,inj⟩ := hi
  let : Nonempty Y := ⟨w⟩
  let j := Function.invFunOn e V
  have hj : Tendsto j (𝓝 (e w)) (𝓝 w) := by
    rw [← he,Tendsto,map_map,map_congr
      (show j ∘ e =ᶠ[𝓝 w] id from
        (eventually_mem_set.mpr hV).mono fun _ h => inj.leftInvOn_invFunOn h),map_id]
  have hv : Tendsto v (𝓝 x) (𝓝 (e w)) := by rw [← b]; exact cv
  have mV := image_mem_map (m := e) hV
  rw [he] at mV
  have ev : e ∘ j ∘ v =ᶠ[𝓝 x] v := (hv.eventually (eventually_mem_set.mpr mV)).mono
    fun _ h => Function.invFunOn_eq h
  have lv : (j ∘ v) x = w := by
    rw [Function.comp_apply,b]
    exact inj.leftInvOn_invFunOn (mem_of_mem_nhds hV)
  have cl : ContinuousAt (j ∘ v) x := by
    rw [ContinuousAt,lv]
    exact hj.comp hv
  have et : (fun y => g (t y) (v y)) =ᶠ[𝓝 x] (fun y => f (t y) ((j ∘ v) y)) := by
    have tend := (ambient_cont IsEmbedding.id ht).tendsto.prodMk_nhds (hj.comp hv)
    filter_upwards [tend.eventually eq,ev] with y hy ey
    exact (congrArg (g (t y)) ey.symm).trans hy
  exact (show P S v x ↔ P S (e ∘ j ∘ v) x from
    ⟨fun hv => loc hv ev.symm,fun hv => loc hv ev⟩).trans
    ((hp _ lv cl).symm.trans ((hf.plots _ _ (Prod.ext rfl lv) ht cl).trans
      ⟨fun h => loc h et.symm,fun h => loc h et⟩))

theorem test_id (loc : LocalPlots P) {x : X} (h : ∀ᶠ z in 𝓝 (s,x), g z.1 z.2 = z.2) :
    Test P P g (s,x) := by
  have e : track g =ᶠ[𝓝 (s,x)] id := h.mono fun _ h => Prod.ext rfl h
  refine ⟨by rw [map_congr e,map_id,e.eq_of_nhds]; rfl,⟨_,e,?_⟩,?_⟩
  · exact fun _ ha _ hb eq => ha.symm.trans (eq.trans hb)
  · intro m S y t v hy ht cv
    have c : Tendsto (fun z => (t z,v z)) (𝓝 y) (𝓝 (s,x)) := by
      rw [← hy]
      exact (ambient_cont IsEmbedding.id ht).prodMk cv
    have eg : (fun z => g (t z) (v z)) =ᶠ[𝓝 y] v := c.eventually h
    exact ⟨fun h => loc h eg.symm,fun h => loc h eg⟩
end Transfer

theorem square_iff (p : Plane) (δ : ℝ) : p ∈ square δ ↔ ‖p‖ < δ := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  rfl

theorem small_compact {δ ρ : ℝ} (h : δ < ρ) (r : Bool) :
    IsCompact {w : Domain k q (zone r ρ) | ‖w.2.val‖ ≤ δ} := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  let B : Set Plane := if r then {p | p.1 ≤ 0 ∧ 0 ≤ p.2} else {p | 0 ≤ p.1}
  have hb : IsClosed B := by
    cases r
    · exact isClosed_le continuous_const continuous_fst
    · exact (isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd)
  let K := Metric.closedBall 0 δ ∩ B
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right hb
  have sub : K ⊆ range (Subtype.val : zone r ρ → Plane) := by
    intro p hp
    have hm := (square_iff p ρ).mpr ((show ‖p‖ ≤ δ by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1).trans_lt h)
    exact ⟨⟨p,by cases r <;> exact ⟨hm,hp.2⟩⟩,rfl⟩
  have c := (isCompact_univ (X := Rim k q)).prod
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk sub)
  have e : {w : Domain k q (zone r ρ) | ‖w.2.val‖ ≤ δ} =
      univ ×ˢ (Subtype.val ⁻¹' K : Set (zone r ρ)) := by
    ext w
    have m : w.2.val ∈ B := by cases r <;> exact w.2.property.2
    simp [K,m]
  rwa [e]

structure Cut (δ : ℝ) where
  χ : Plane → ℝ
  smooth : ContDiff ℝ ∞ χ
  values : ∀ p, χ p ∈ unitInterval
  small : ∀ p ∈ square (δ/4), χ p = 1
  large : ∀ p, δ/2 < ‖p‖ → χ p = 0

def cutoff {δ : ℝ} (h : 0 < δ) : Cut δ := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  refine ⟨fun p => b p.1 * b p.2,
    (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd),
    fun p => ⟨mul_nonneg b.nonneg b.nonneg,
      (mul_le_of_le_one_right b.nonneg b.le_one).trans b.le_one⟩,?_,?_⟩
  · intro p hp
    have one (x : ℝ) (hx : |x| < δ/4) : b x = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall,Real.dist_eq,b] using hx.le)
    rw [one _ hp.1,one _ hp.2,mul_one]
  · intro p hp
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,lt_max_iff] at hp
    have zero (x : ℝ) (hx : δ/2 < |x|) : b x = 0 :=
      b.zero_of_le_dist (by simpa [Real.dist_eq,b] using hx.le)
    rcases hp with h|h
    · rw [zero _ h,zero_mul]
    · rw [zero _ h,mul_zero]

variable {δ : ℝ}

def Cut.time (b : Cut δ) (s t : ℝ) (p : Plane) := s + (t-s)*b.χ p

@[simp] theorem Cut.start (b : Cut δ) (s : ℝ) (p : Plane) : b.time s s p = s := by
  simp [Cut.time]

theorem Cut.between (b : Cut δ) (s t : unitInterval) (p : Plane) :
    b.time s t p ∈ unitInterval := by
  have h := convex_Icc (0 : ℝ) 1 s.property t.property
    (sub_nonneg.mpr (b.values p).2) (b.values p).1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at h
  rwa [show b.time s t p = (1-b.χ p)*s.val + b.χ p*t.val by unfold Cut.time; ring]


section Strip
variable {X : Type u} [TopologicalSpace X] {P : Plots X} {r : Bool} {ρ σ s : ℝ}
  {c : Domain k q (zone r σ) → X} {f : ℝ → Domain k q (zone r ρ) → X}

def inner (k q : ℕ) (r : Bool) (ρ δ : ℝ) : Set (Domain k q (zone r ρ)) :=
  {w | w.2.val ∈ square δ}

theorem open_inner : IsOpen (inner k q r ρ δ) := by
  have o : IsOpen (square δ) := isOpen_lt continuous_fst.abs continuous_const |>.inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact o.preimage (continuous_subtype_val.comp continuous_snd)

structure Strip (P : Plots X) (c : Domain k q (zone r σ) → X)
    (f : ℝ → Domain k q (zone r ρ) → X) (s δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < ρ
  product : openProduct (seamPlots k q _) P c
  inj : InjOn (f s) (inner k q r ρ δ)
  models : ∀ w ∈ inner k q r ρ δ, HasModel c f s w

open Classical in
def extend (f : ℝ → Domain k q (zone r ρ) → X) (s : ℝ) (b : Cut δ) (t : ℝ) (x : X) : X :=
  if h : x ∈ f s '' inner k q r ρ δ then
    f (b.time s t h.choose.2.val) h.choose
  else x

namespace Strip
variable (J : Strip P c f s δ) (b : Cut δ)
include J

theorem eval (t : ℝ) (w) (hw : w ∈ inner k q r ρ δ) :
    extend f s b t (f s w) = f (b.time s t w.2.val) w := by
  have h : f s w ∈ f s '' inner k q r ρ δ := ⟨w,hw,rfl⟩
  have e := J.inj h.choose_spec.1 hw h.choose_spec.2
  unfold extend
  rw [dite_eq_left h,e]

theorem start (x : X) : extend f s b s x = x := by
  by_cases h : x ∈ f s '' inner k q r ρ δ
  · obtain ⟨w,hw,rfl⟩ := h
    rw [J.eval b _ w hw,b.start]
  · simp [extend,h]

theorem slice (w) (hw : w ∈ inner k q r ρ δ) :
    map (f s) (𝓝 w) = 𝓝 (f s w) ∧ ∃ V ∈ 𝓝 w, InjOn (f s) V :=
  (J.models w hw).choose_spec.slice J.product.1

theorem test_inside (loc : LocalPlots P) (w) (hw : w ∈ inner k q r ρ δ) :
    ∀ᶠ x in 𝓝 (s,f s w), Test P P (extend f s b) x := by
  let l := Prod.map (id : ℝ → ℝ) (f s)
  have ml : map l (𝓝 (s,w)) = 𝓝 (s,f s w) := by
    rw [nhds_prod_eq,← prod_map_map_eq',map_id,(J.slice w hw).1,← nhds_prod_eq]
  let τ := fun x : Full k q => b.time s x.1 x.2.2.2
  have dτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add ((contDiff_fst.sub contDiff_const).mul
      (b.smooth.comp contDiff_snd.snd.snd))
  let g := fun t (v : Domain k q (zone r ρ)) => f (b.time s t v.2.val) v
  obtain ⟨G,hG⟩ := J.models w hw
  have hg := hG.reparam (τ := τ) ⟨univ,isOpen_univ,mem_univ _,dτ.contDiffOn⟩
    (fun _ => b.start _ _)
  rw [← ml,eventually_map]
  filter_upwards [pack_emb.continuous.continuousAt.eventually hg.near,
    continuousAt_snd.eventually (open_inner.eventually_mem hw)] with x hx hi
  have topo := hx.topological J.product.1
  have ht : Test (seamPlots k q _) P g x :=
    ⟨topo.1,topo.2,fun t p e ht hp => hx.plots loc J.product t p e ht hp⟩
  refine transfer loc (J.slice _ hi).1 (J.slice _ hi).2 ?_ ht ?_
  · intro m S y v e cv
    exact (J.models x.2 hi).choose_spec.plots loc J.product (fun _ => s) v (Prod.ext rfl e)
      ⟨univ,isOpen_univ,mem_univ _,fun _ => s,contDiffOn_const,EventuallyEq.rfl⟩ cv
  · exact (continuousAt_snd.eventually (open_inner.eventually_mem hi)).mono
      fun y hy => J.eval b y.1 y.2 hy

theorem step [CompactSpace X] [T2Space X] (loc : LocalPlots P) (detect : Detects P) :
    LocalStep P (extend f s b) s := by
  let K := {w : Domain k q (zone r ρ) | ‖w.2.val‖ ≤ δ/2}
  have sub : K ⊆ inner k q r ρ δ := fun w hw =>
    (square_iff _ _).mpr (lt_of_le_of_lt hw (half_lt_self J.pos))
  have ck : IsCompact K := small_compact ((half_lt_self J.pos).trans J.lt) r
  have cK : ContinuousOn (f s) K := fun w hw =>
    (show ContinuousAt (f s) w from (J.slice w (sub hw)).1.le).continuousWithinAt
  have off (x) (hx : x ∉ f s '' K) (t : ℝ) : extend f s b t x = x := by
    by_cases h : x ∈ f s '' inner k q r ρ δ
    · obtain ⟨w,hw,rfl⟩ := h
      have hn : δ/2 < ‖w.2.val‖ := lt_of_not_ge fun h => hx ⟨w,h,rfl⟩
      rw [J.eval b _ w hw]
      simp [Cut.time,b.large _ hn]
    · simp [extend,h]
  apply step_of_tests detect (J.start b)
  intro x
  by_cases h : x ∈ f s '' K
  · obtain ⟨w,hw,rfl⟩ := h
    exact J.test_inside b loc w (sub hw)
  · have o := (ck.image_of_continuousOn cK).isClosed.isOpen_compl
    filter_upwards [continuousAt_snd.eventually (o.eventually_mem h)] with y hy
    exact test_id loc ((continuousAt_snd.eventually (o.eventually_mem hy)).mono
      fun z hz => off _ hz z.1)

theorem exact_near (t : ℝ) (w : Domain k q (zone r ρ)) (h : w.2.val ∈ square (δ/4)) :
    extend f s b t (f s w) = f t w := by
  have lt : δ/4 < δ := by linarith [J.pos]
  have hw : w ∈ inner k q r ρ δ := ⟨h.1.trans lt,h.2.trans lt⟩
  rw [J.eval b _ w hw]
  simp [Cut.time,b.small _ h]

end Strip
end Strip


section Geometry
variable (Z : Trace a D)

/-- Both ends of the parametrized cylinder lie on its intrinsic boundary. -/
theorem bottom_mem (x : L.X) : Z.parametrization (x,0) ∈ boundary Z.cylinder.smooth := by
  let J := (param Z).symm.trans (((Homeomorph.refl L.X).prodCongr
    unitInterval.symmHomeomorph).trans (param Z))
  have h : J (Z.parametrization (x,0)) = Z.top.map x := by
    rw [Z.level]
    change param Z ((Homeomorph.refl L.X) ((param Z).symm (param Z (x,0))).1,
      unitInterval.symm ((param Z).symm (param Z (x,0))).2) = param Z (x,1)
    rw [Homeomorph.symm_apply_apply,unitInterval.symm_zero]
    rfl
  rw [mapBoundary (W := Z.cylinder) (Y := Z.cylinder) J,h]
  exact (Z.top.incl x).property

theorem top_iff (p : Rim k q × leftHalf Z.step.glue.rounding.radius) :
    Z.step.glue.rounding.left p ∈ range Z.top.map ↔ p.2.val.1 = 0 := by
  let R := Z.step.glue.rounding
  constructor
  · rintro ⟨x,hx⟩
    exact (R.leftFace _).mp (hx ▸ (show Z.top.map x ∈ boundary Z.cylinder.smooth from
      (Z.top.incl x).property))
  intro h
  let v : unitInterval → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨t.val • p.2.val,(square_iff _ _).mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
        ((square_iff _ _).mp p.2.property.1)),by simp [h]⟩)
  have cv : Continuous v := by unfold v; fun_prop
  let f : unitInterval → boundary Z.cylinder.smooth := fun t =>
    ⟨R.left (v t),(R.leftFace _).mpr (by simp [v,h])⟩
  have cf : Continuous f := (R.leftProduct.1.continuous.comp cv).subtype_mk _
  have e0 : v 0 = (p.1,⟨0,zeroSquare Z,le_rfl⟩) := Prod.ext rfl (Subtype.ext (by simp [v]))
  have e1 : v 1 = p := Prod.ext rfl (Subtype.ext (by simp [v]))
  have m : (0 : unitInterval) ∈ f ⁻¹' range Z.top.incl :=
    ⟨a.a (rim p.1),Subtype.ext ((centerLeft Z _ (zeroSquare Z)).symm.trans
      (congrArg R.left e0.symm))⟩
  have all := (Z.top.components.preimage cf).eq_univ ⟨_,m⟩
  obtain ⟨x,hx⟩ := (show (1 : unitInterval) ∈ f ⁻¹' range Z.top.incl from
    all.symm ▸ mem_univ _)
  exact ⟨x,(congrArg Subtype.val hx).trans (congrArg R.left e1)⟩

theorem wall_thin (z : Wall k q) : range wall ∉ 𝓝 (wall z) := by
  let x : Disk k := (wall z).1
  intro h
  have hn : {u : Disk k | (u,z.2) ∈ range wall} ∈ 𝓝 x :=
    (show ContinuousAt (fun u : Disk k => (u,z.2)) x from
      continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds h
  rw [nhds_subtype_eq_comap] at hn
  obtain ⟨W,hw,hW⟩ := mem_comap.mp hn
  have hx : x.val ∈ closure (Metric.ball (0 : V k) 1) := by
    rw [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right]
    exact x.property
  obtain ⟨v,hv,hb⟩ := mem_closure_iff_nhds.mp hx W hw
  rw [Metric.mem_ball,dist_zero_right] at hb
  let u : Disk k := ⟨v,hb.le⟩
  obtain ⟨w,ew⟩ := (show (u,z.2) ∈ range wall from hW (a := u) hv)
  have ex : w.1.val = v := congrArg (fun b : Handle k q => b.1.val) ew
  exact hb.ne (ex ▸ w.1.property)

/-- On the negative side of the top ray an open piece of the total chart
comes from the old summand alone. An attached point there would force
a relative neighborhood in the handle to lie inside its wall. -/
theorem attached_nonneg (p : Rim k q × leftHalf Z.step.glue.rounding.radius)
    (w : Wall k q) (e : Z.step.glue.rounding.left p = Z.top.map (a.a w)) :
    0 ≤ p.2.val.2 := by
  by_contra! hn
  let R := Z.step.glue.rounding
  let B := Z.step.glue
  let U := {x : Rim k q × R.domain | (R.change.symm x.2).val.2 < 0}
  have ou : IsOpen U := isOpen_lt
    (continuous_subtype_val.comp (R.change.symm.continuous.comp continuous_snd)).snd
    continuous_const
  have m : B.block (wall w) ∈ R.chart '' U := by
    rw [← (B.meet (R.left p) _).mpr ⟨w,e.symm,rfl⟩,R.oldChart]
    exact ⟨_,by simpa [U] using hn,rfl⟩
  apply wall_thin w
  apply mem_of_superset (B.blockEmb.continuous.continuousAt.preimage_mem_nhds
    ((R.product.1.isOpenMap _ ou).mem_nhds m))
  rintro x ⟨y,hy,ey⟩
  let b := R.change.symm y.2
  have hu := b.property.2.resolve_right (not_le.mpr (show b.val.2 < 0 from hy))
  let l : Rim k q × leftHalf R.radius := (y.1,⟨b.val,b.property.1,hu⟩)
  have hm : B.old (R.left l) = B.block x := by
    rw [R.oldChart,← ey]
    exact congrArg R.chart (Prod.ext rfl (R.change.apply_symm_apply _))
  obtain ⟨v,_,hv⟩ := (B.meet _ _).mp hm
  exact ⟨v,hv⟩

end Geometry

theorem blend_pos (t : unitInterval) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < (1-t.val)*x + t.val*y := by
  rcases (show 0 ≤ t.val from t.property.1).eq_or_lt with h|h
  · simpa [← h] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le)
      (mul_pos h hy)

theorem blend_zero (t : unitInterval) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : x = 0 ↔ y = 0) : (1-t.val)*x + t.val*y = 0 ↔ y = 0 := by
  by_cases h : y = 0
  · simp [e.mpr h,h]
  · exact iff_of_false (blend_pos t (hx.lt_of_ne (Ne.symm (mt e.mp h)))
      (hy.lt_of_ne (Ne.symm h))).ne' h

variable (T : Trace a C) (Z : Trace a D)

theorem attached_of_nonneg (p : Rim k q × leftHalf Z.step.glue.rounding.radius)
    (hu : p.2.val.1 = 0) (hv : 0 ≤ p.2.val.2) :
    ∃ w, Z.step.glue.rounding.left p = Z.top.map (a.a w) := by
  let b : Rim k q × quadrant Z.step.glue.rounding.radius :=
    (p.1,⟨p.2.val,p.2.property.1,hu.le,hv⟩)
  obtain ⟨w,hw,_⟩ := (Z.step.glue.meet _ _).mp ((leftRight Z p b).mpr ⟨rfl,rfl⟩)
  exact ⟨w,hw.symm⟩

theorem left_geometry (t : unitInterval) (p : Rim k q × leftHalf T.step.glue.rounding.radius)
    (hs : p.2.val ∈ square Z.step.glue.rounding.radius)
    (h : baseMap T Z (T.step.glue.rounding.left p) ∈ range Z.step.glue.rounding.left) :
    ((family T Z t).left p ∈ range Z.top.map ↔ p.2.val.1 = 0) ∧
    (∀ x, (family T Z t).left p ≠ Z.parametrization (x,0)) ∧
    (∀ w, (family T Z t).left p = Z.top.map (a.a w) → 0 ≤ p.2.val.2) := by
  let A := T.step.glue.rounding
  let B := Z.step.glue.rounding
  obtain ⟨y,ey⟩ := h
  have u : y.2.val.1 = 0 ↔ p.2.val.1 = 0 := by
    rw [← B.leftFace,← A.leftFace,ey]
    exact ((baseTransport T Z).boundaryPres _).symm
  have m : blend t.val y.2.val p.2.val ∈ leftHalf B.radius :=
    ⟨blend_square y.2.property.1 hs t,add_nonneg
      (mul_nonneg (sub_nonneg.mpr t.property.2) y.2.property.2)
      (mul_nonneg t.property.1 p.2.property.2)⟩
  let l : Rim k q × leftHalf B.radius :=
    (rimBlend t.val y.1 p.1,⟨_,m⟩)
  have e : (family T Z t).left p = B.left l :=
    interpolate_apply B.leftProduct.1.injective t.val _ p.1 p.2.val y ey m
  rw [e]
  have top : B.left l ∈ range Z.top.map ↔ p.2.val.1 = 0 :=
    (top_iff Z l).trans (blend_zero t y.2.property.2 p.2.property.2 u)
  refine ⟨top,?_,?_⟩
  · intro x ex
    have h0 := (B.leftFace l).mp (ex.symm ▸ bottom_mem Z x)
    obtain ⟨b,hb⟩ := (top_iff Z l).mpr h0
    rw [Z.level] at hb
    exact one_ne_zero (show (1:unitInterval) = 0 from
      congrArg Prod.snd (Z.product.1.1.injective (hb.trans ex)))
  · intro w ew
    have hu := top.mp ⟨_,ew.symm⟩
    have hv := attached_nonneg Z l w ew
    by_contra! hn
    have hy : y.2.val.2 < 0 := by
      by_contra! ha
      obtain ⟨b,hb⟩ := attached_of_nonneg Z y (u.mpr hu) ha
      have ht := (baseMap T Z).injective (ey.symm.trans (hb.trans (base_top T Z _).symm))
      exact hn.not_ge (attached_nonneg T p b ht)
    change 0 ≤ (1-t.val)*y.2.val.2 + t.val*p.2.val.2 at hv
    linarith [blend_pos t (neg_pos.mpr hy) (neg_pos.mpr hn)]

theorem right_geometry (t : unitInterval) (p : Rim k q × quadrant T.step.glue.rounding.radius)
    (hs : p.2.val ∈ square Z.step.glue.rounding.radius)
    (h : T.step.glue.rounding.right p ∈ range Z.step.glue.rounding.right) :
    ((family T Z t).right p ∈ range wall ↔ p.2.val.1 = 0) ∧
    ((family T Z t).right p ∈ freeFace k q ↔ p.2.val.2 = 0) := by
  let A := T.step.glue.rounding
  let B := Z.step.glue.rounding
  obtain ⟨y,ey⟩ := h
  have u : y.2.val.1 = 0 ↔ p.2.val.1 = 0 := by rw [← B.rightWall,← A.rightWall,ey]
  have v : y.2.val.2 = 0 ↔ p.2.val.2 = 0 := by rw [← B.rightFree,← A.rightFree,ey]
  have m : blend t.val y.2.val p.2.val ∈ quadrant B.radius :=
    ⟨blend_square y.2.property.1 hs t,
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) y.2.property.2.1)
        (mul_nonpos_of_nonneg_of_nonpos t.property.1 p.2.property.2.1),
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) y.2.property.2.2)
        (mul_nonneg t.property.1 p.2.property.2.2)⟩
  let l : Rim k q × quadrant B.radius := (rimBlend t.val y.1 p.1,⟨_,m⟩)
  have e : (family T Z t).right p = B.right l :=
    interpolate_apply B.rightProduct.1.injective t.val _ p.1 p.2.val y ey m
  rw [e,B.rightWall,B.rightFree]
  refine ⟨?_,blend_zero t y.2.property.2.2 p.2.property.2.2 v⟩
  have neg := blend_zero t (neg_nonneg.mpr y.2.property.2.1) (neg_nonneg.mpr p.2.property.2.1)
    (by simpa using u)
  change (1-t.val)*y.2.val.1 + t.val*p.2.val.1 = 0 ↔ _
  simpa only [mul_neg,← neg_add,neg_eq_zero] using neg


abbrev Left (T : Trace a C) := Domain k q (zone false T.step.glue.rounding.radius)
abbrev Right (T : Trace a C) := Domain k q (zone true T.step.glue.rounding.radius)

def leftMotion : ℝ → Left T → Z.cylinder.X :=
  motion (r := false) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
    (baseMap T Z ∘ T.step.glue.rounding.left) Z.step.glue.rounding.left

def rightMotion : ℝ → Right T → Handle k q :=
  motion (r := true) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
    T.step.glue.rounding.right Z.step.glue.rounding.right

structure Pair (s : unitInterval) (δ : ℝ) : Prop where
  left : Strip (r := false) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
    (charts Z.cylinder.smooth) Z.step.glue.rounding.left (leftMotion T Z) s.val δ
  right : Strip (r := true) (ρ := T.step.glue.rounding.radius) (σ := Z.step.glue.rounding.radius)
    (handlePlots k q) Z.step.glue.rounding.right (rightMotion T Z) s.val δ
  top : ∀ t : unitInterval, ∀ p : Left T, p.2.val ∈ square δ →
    (leftMotion T Z t.val p ∈ range Z.top.map ↔ p.2.val.1 = 0) ∧
    (∀ x, leftMotion T Z t.val p ≠ Z.parametrization (x,0)) ∧
    (∀ w, leftMotion T Z t.val p = Z.top.map (a.a w) → 0 ≤ p.2.val.2)
  sides : ∀ t : unitInterval, ∀ p : Right T, p.2.val ∈ square δ →
    (rightMotion T Z t.val p ∈ range wall ↔ p.2.val.1 = 0) ∧
    (rightMotion T Z t.val p ∈ freeFace k q ↔ p.2.val.2 = 0)
  agree : ∀ t : unitInterval, ∀ (p : Left T) (b : Right T), p.2.val ∈ square δ →
    p.1 = b.1 → p.2.val = b.2.val →
    Z.step.glue.old (leftMotion T Z t.val p) = Z.step.glue.block (rightMotion T Z t.val b)

theorem pair_exists (s : unitInterval) : ∃ δ : ℝ, Pair T Z s δ := by
  let : T2Space Z.cylinder.X := Z.cylinder.smooth.topologicalManifold.hausdorff
  obtain ⟨l,hl,il,ml⟩ := (overlap_left T Z).uniform s.property
  obtain ⟨g,hg,ig,mg⟩ := (overlap_right T Z).uniform s.property
  obtain ⟨r,hr,bl,bg⟩ := baseOverlap T Z
  obtain ⟨w,hw,eq⟩ := family_wall T Z
  let A := T.step.glue.rounding
  let B := Z.step.glue.rounding
  let δ := min (min (min l g) (min r w)) (min A.support B.radius)
  have pos : 0 < δ := lt_min (lt_min (lt_min hl hg) (lt_min hr hw))
    (lt_min A.pos (B.pos.trans B.small))
  have lt : δ < A.radius := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) A.small
  have sub (p : Plane) (h : p ∈ square δ) :
      p ∈ square l ∧ p ∈ square g ∧ p ∈ square r ∧ p ∈ square w ∧ p ∈ square B.radius := by
    simp only [square_iff,δ,lt_min_iff] at h ⊢
    exact ⟨h.1.1.1,h.1.1.2,h.1.2.1,h.1.2.2,h.2.2⟩
  refine ⟨δ,⟨pos,lt,(overlap_left T Z).second,il.mono (fun _ h => (sub _ h).1),
    fun p h => ml p (sub _ h).1⟩,
    ⟨pos,lt,(overlap_right T Z).second,ig.mono (fun _ h => (sub _ h).2.1),
    fun p h => mg p (sub _ h).2.1⟩,?_,?_,?_⟩
  · exact fun t p h => left_geometry T Z t p (sub _ h).2.2.2.2 (bl p (sub _ h).2.2.1)
  · exact fun t p h => right_geometry T Z t p (sub _ h).2.2.2.2 (bg p (sub _ h).2.2.1)
  · exact fun t p b h => eq t p b (sub _ h).2.2.2.1

variable {T Z} {s : unitInterval}

theorem Pair.common (J : Pair T Z s δ) (χ : Cut δ) (t : unitInterval) (w : Wall k q) :
    Z.step.glue.old (extend (leftMotion T Z) s.val χ t.val (Z.top.map (a.a w))) =
    Z.step.glue.block (extend (rightMotion T Z) s.val χ t.val (wall w)) := by
  let A := T.step.glue.rounding
  let B := Z.step.glue
  let l := leftMotion T Z
  let g := rightMotion T Z
  have orig : B.old (Z.top.map (a.a w)) = B.block (wall w) := (B.meet _ _).mpr ⟨w,rfl,rfl⟩
  by_cases h : wall w ∈ g s.val '' inner k q true A.radius δ
  · obtain ⟨b,hb,eb⟩ := h
    have u := (J.sides s b hb).1.mp ⟨w,eb.symm⟩
    let p : Left T := (b.1,⟨b.2.val,b.2.property.1,u.ge⟩)
    have e : l s.val p = Z.top.map (a.a w) := B.oldEmb.injective
      ((J.agree s p b hb rfl rfl).trans ((congrArg B.block eb).trans orig.symm))
    rw [← e,← eb,J.left.eval χ _ p hb,J.right.eval χ _ b hb]
    exact J.agree ⟨_,χ.between s t p.2.val⟩ p b hb rfl rfl
  have off : Z.top.map (a.a w) ∉ l s.val '' inner k q false A.radius δ := by
    rintro ⟨p,hp,ep⟩
    have u := (J.top s p hp).1.mp ⟨_,ep.symm⟩
    have v := (J.top s p hp).2.2 w ep
    let b : Right T := (p.1,⟨p.2.val,p.2.property.1,u.le,v⟩)
    exact h ⟨b,hp,B.blockEmb.injective
      ((J.agree s p b hp rfl rfl).symm.trans ((congrArg B.old ep).trans orig))⟩
  unfold extend
  rw [dite_eq_right off,dite_eq_right h]
  exact orig

theorem Pair.respects (J : Pair T Z s δ) (χ : Cut δ) (t : unitInterval) :
    Respects Z (extend (leftMotion T Z) s.val χ t.val)
      (extend (rightMotion T Z) s.val χ t.val) := by
  let A := T.step.glue.rounding
  let B := Z.step.glue
  let l := leftMotion T Z
  let g := rightMotion T Z
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ l s.val '' inner k q false A.radius δ
    · obtain ⟨p,hp,rfl⟩ := h
      rw [J.left.eval χ _ p hp]
      exact (J.top ⟨_,χ.between s t p.2.val⟩ p hp).1.trans (J.top s p hp).1.symm
    · unfold extend
      rw [dite_eq_right h]
  · intro x
    by_cases h : x ∈ g s.val '' inner k q true A.radius δ
    · obtain ⟨p,hp,rfl⟩ := h
      rw [J.right.eval χ _ p hp]
      exact (J.sides ⟨_,χ.between s t p.2.val⟩ p hp).1.trans (J.sides s p hp).1.symm
    · unfold extend
      rw [dite_eq_right h]
  · intro x
    by_cases h : x ∈ g s.val '' inner k q true A.radius δ
    · obtain ⟨p,hp,rfl⟩ := h
      rw [J.right.eval χ _ p hp]
      exact (J.sides ⟨_,χ.between s t p.2.val⟩ p hp).2.trans (J.sides s p hp).2.symm
    · unfold extend
      rw [dite_eq_right h]
  · intro z y e
    apply B.oldEmb.injective
    rw [J.common χ t z,e]
    exact ((B.meet _ _).mpr ⟨y,rfl,rfl⟩).symm
  · intro z
    let b : Right T := (z,⟨0,zeroSquare T,le_rfl,le_rfl⟩)
    have hb : b.2.val ∈ square (δ/4) := (square_iff _ _).mpr (by
      change ‖(0:Plane)‖ < δ/4
      rw [norm_zero]
      exact div_pos J.right.pos (by norm_num))
    have e (u : unitInterval) : rightMotion T Z u.val b = wall (rim z) :=
      (family_center T Z u z).2
    exact (congrArg (extend (rightMotion T Z) s.val χ t.val) (e s).symm).trans
      ((J.right.exact_near χ _ _ hb).trans (e t))
  · intro x
    have h : Z.parametrization (x,0) ∉ l s.val '' inner k q false A.radius δ := by
      rintro ⟨p,hp,e⟩
      exact (J.top s p hp).2.1 x e
    unfold extend
    rw [dite_eq_right h]

theorem extensionAt (T : Trace a C) (Z : Trace a D) (s : unitInterval) : ExtensionAt T Z s := by
  let : CompactSpace L.X := L.closed.1
  let : CompactSpace Z.cylinder.X := (param Z).compactSpace
  let : T2Space Z.cylinder.X := Z.cylinder.smooth.topologicalManifold.hausdorff
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let : CompactSpace (Disk q) := Surgery.Radial.ballCompact
  obtain ⟨δ,J⟩ := pair_exists T Z s
  let χ := cutoff J.left.pos
  have det : Detects (handlePlots k q) := by
    intro m S p x h
    exact ambient_cont (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal) h
  refine ⟨_,_,J.left.step χ (localCharts _) (fun h => h.1),
    J.right.step χ (localAmbient _) det,J.respects χ,?_⟩
  filter_upwards with t
  exact ⟨δ/4,div_pos J.left.pos (by norm_num),J.left.exact_near χ t.val,
    J.right.exact_near χ t.val⟩

end Corner

theorem align : alignType.{u} := by
  intro d k q L M a C D _ _ T Z hk hi
  exact align_of_local T Z hk hi (Corner.extensionAt T Z)

end JointTopology.RelativeTrace.Sharp
