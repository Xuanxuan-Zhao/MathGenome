import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagLineCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal Bundle
open scoped Bundle
variable {K : Type} [RCLike K] {r n : ℕ}

private def blocks (K : Type) [RCLike K] (h : n = r) :
    Std K r ≃ₗ[K] (Fin n → Std K 1) where
  toFun v i _ := v (Fin.cast h i)
  invFun v i := v (Fin.cast h.symm i) 0
  left_inv := by intro v; ext i; simp
  right_inv := by intro v; ext i j; fin_cases j; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private lemma inverseContinuous {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (V : VBundle K X) (h : V.rank = r) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, Std K r ≃ₗ[K] V.E (x z))
    (ha : ∀ v, Continuous fun z => (⟨x z,a z v⟩ : V.Total))
    (v : ∀ z, V.E (x z)) (hv : Continuous fun z => (⟨x z,v z⟩ : V.Total)) :
    Continuous fun z => (a z).symm (v z) := by
  subst r
  exact FrameEquivalence.inverse_cont x hx a ha v hv

theorem lineCoordinates : lineCoordinatesType := by
  intro K _ r _ P Q U V m L D f a hP hQ _ hG _ _ _ p hp W hW hw
  obtain ⟨R,hR,hact,m',⟨J⟩⟩ := hW
  obtain ⟨⟨δ,_,diag,action⟩,_,orbit,base⟩ := hG
  have over (t : E K r) : U.proj t = p (D.proj t) :=
    (base t).1.symm.trans (hp _).symm
  have col (t : E K r) (i : Fin r) : R.proj (a.toFun t i) = f (D.proj t) i := by
    have e := a.over_base t
    rw [hQ.1] at e
    rw [hR, ← hP.1]
    exact congrFun e i
  choose s hs using FrameEquivalence.point D
  choose A hA _ using fun y => L.linear (p y) (s y) (by rw [over,hs])
  choose C hC _ using fun y (i : Fin r) =>
    J.linear (f y i) (a.toFun (s y) i) (by rw [col,hs])
  let coord (y : Flag V) := (A y).symm.trans ((blocks K L.rank).trans
    (LinearEquiv.piCongrRight fun i => C y (Fin.cast L.rank i)))
  refine ⟨⟨fun _ => hw,coord,?_⟩⟩
  intro j
  let i := Fin.cast L.rank j
  let q : C(Flag V,LineSpaces.Infinite K) :=
    ⟨fun y => f y i,(continuous_apply i).comp f.continuous⟩
  apply (inducing_pullbackTotalSpaceEmbedding W.F W.E q).continuous_iff.mpr
  have cp := Pullback.continuous_proj V.F V.E p
  refine cp.prodMk ?_
  change Continuous fun z : (V.pullback p).Total =>
    (⟨f z.1 i,coord z.1 z.2 j⟩ : W.Total)
  -- Changing the lift acts on the input frame and the corresponding
  -- output line by the same one-dimensional transformation.
  have formula (y : Flag V) (t : E K r) (ht : D.proj t = y)
      (v : Std K r) (u : V.E (p y)) (e : L.ev t v = ⟨p y,u⟩) :
      J.ev (a.toFun t i) (fun _ => v i) = ⟨f y i,coord y u j⟩ := by
    obtain ⟨g,rfl⟩ := (orbit (s y) t).mp ((hs y).trans ht.symm)
    rw [action,L.act,hA] at e
    have eu : A y ((δ g).val v) = u := TotalSpace.mk_inj.mp e
    have eg : (g i).val (fun _ => v i) = fun _ => (δ g).val v i := by
      ext k
      fin_cases k
      exact (diag g v i).symm
    rw [a.equivariant,hQ.2.1]
    change J.ev (P.action.act (a.toFun (s y) i) (g i)) _ = _
    rw [hP.2.1,← hact,J.act,hC]
    change (⟨f y i,C y i ((g i).val (fun _ => v i))⟩ : W.Total) =
      ⟨f y i,C y i (fun _ => (A y).symm u i)⟩
    rw [eg,← eu,LinearEquiv.symm_apply_apply]
  apply FrameEquivalence.localCont
  intro z
  obtain ⟨c,_,hz⟩ := D.covers z.1
  let O := (V.pullback p).proj ⁻¹' c.baseSet
  refine ⟨O,c.isOpen_baseSet.preimage cp,hz,?_⟩
  let x : O → c.baseSet := fun w => ⟨w.val.1,w.property⟩
  let t : O → E K r := fun w => c.section (x w)
  have cx : Continuous fun w : O => w.val.1 := cp.comp continuous_subtype_val
  have ct : Continuous t := FrameEquivalence.section_cont (B := D) c x (cx.subtype_mk _)
  have ht (w : O) : D.proj (t w) = w.val.1 := c.section_proj (x w)
  choose b hb _ using fun w : O => L.linear (p w.val.1) (t w) (by rw [over,ht])
  let v (w : O) := (b w).symm w.val.2
  have cv : Continuous v := by
    apply inverseContinuous V L.rank (fun w : O => p w.val.1) (p.continuous.comp cx)
      b _ (fun w => w.val.2) ((Pullback.continuous_lift V.F V.E p).comp continuous_subtype_val)
    intro u
    exact (L.cont.comp (ct.prodMk (continuous_const (y := u)))).congr fun w => hb w u
  have cc : Continuous fun w : O => a.toFun (t w) i :=
    (continuous_apply i).comp (a.toFun.continuous.comp ct)
  have cd : Continuous fun w : O => (fun _ : Fin 1 => v w i) :=
    continuous_pi fun _ => (continuous_apply i).comp cv
  apply (J.cont.comp (cc.prodMk cd)).congr
  intro w
  exact formula _ _ (ht w) (v w) w.val.2 (by rw [hb]; simp [v])
end JointTopology.Bundles.TorusLines
