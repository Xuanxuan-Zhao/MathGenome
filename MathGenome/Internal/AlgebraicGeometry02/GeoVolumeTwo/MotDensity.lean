import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDensity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
noncomputable section
namespace GeoVolumeTwo.MotDensity
open MotSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def density := D.{u}

variable {X Y : Scheme.{u}}

private lemma etaleDiscrete (f : Y ⟶ X) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(X, U) Γ(Y, V) := f.etale_appLE hU hV e
  change Algebra.QuasiFinite Γ(X, U) Γ(Y, V)
  infer_instance

lemma Chain.map (f : Y ⟶ X) [Etale f] {r : ℕ} {y : Y} (h : Chain Y r y) :
    Chain X r (f y) := by
  have := etaleDiscrete f
  induction r generalizing y with
  | zero => trivial
  | succ r ih =>
    obtain ⟨z, hzy, ne, hz⟩ := h
    exact ⟨f z, hzy.map f.continuous, fun e =>
      ne ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hzy e rfl), ih hz⟩

lemma Chain.specialize {r : ℕ} {x y : X} (h : Chain X r y) (hy : y ⤳ x) :
    Chain X r x := by
  cases r with
  | zero => trivial
  | succ r =>
    obtain ⟨z, hz, ne, h'⟩ := h
    refine ⟨z, hz.trans hy, fun e => ne ?_, h'⟩
    subst z
    exact (hz.antisymm hy).eq

theorem composition : Specs.GeoVolumeTwo.MotDensity.composition.{u} := by
  intro X Y Z i j _ _ r hj hi x hx
  by_cases e : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := e
    apply Chain.map j
    apply hi
    rintro ⟨z, rfl⟩
    exact hx ⟨z, rfl⟩
  · exact hj x e

private def pointClosure (x : X) : IrreducibleCloseds X :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

private lemma chainBound {x : X} {r : ℕ} (h : Chain X r x) :
    (r : ℕ∞) ≤ Order.coheight (pointClosure x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    obtain ⟨y, hy, ne, h⟩ := h
    have lt : pointClosure x < pointClosure y := by
      refine lt_of_le_not_ge (specializes_iff_closure_subset.mp hy) fun e => ne ?_
      exact (hy.antisymm (specializes_iff_closure_subset.mpr e)).eq
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih h) 1).trans (Order.coheight_add_one_le lt)

theorem triviality : Specs.GeoVolumeTwo.MotDensity.triviality.{u} := by
  intro X r B hd h
  apply top_unique
  intro x _
  by_contra hx
  apply hd.not_ge
  have hb := WithBot.coe_le_coe.mpr (chainBound (h x hx))
  exact_mod_cast hb.trans (Order.coheight_le_krullDim (pointClosure x))

/-- Work directly with the finitely many generic points of the closed
source. Their images generate the entire image closure by specialization. -/
lemma closureImage [IsNoetherian Y] (f : Y ⟶ X) {s : Set Y} (hs : IsClosed s)
    {x : X} (hx : x ∈ closure (f '' s)) : ∃ y ∈ s, f y ⤳ x := by
  obtain ⟨S, hf, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [Set.sUnion_eq_biUnion, Set.image_iUnion] at hx
  simp only [Set.image_iUnion] at hx
  rw [hf.closure_biUnion] at hx
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp hx
  have hg := (hi t ht).isGenericPoint_genericPoint (hc t ht)
  exact ⟨_, Set.mem_sUnion_of_mem hg.mem ht, (hg.image f.continuous).specializes hx⟩

variable {k : Type u} [Field k]

lemma noetherian {T : SchemeOverRing k} (ht : smProperty k T) : IsNoetherian T.left := by
  have := ht.2.1
  have := ht.2.2.1
  have := QuasiCompact.compactSpace_of_compactSpace T.hom
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian T.hom }

lemma partSm {T : SchemeOverRing k} (ht : smProperty k T) (B : T.left.Opens) :
    smProperty k (part T B) := by
  have := noetherian ht
  obtain ⟨hs, hl, hq, n, i, hi⟩ := ht
  refine ⟨?_, ?_, ?_, n, Over.homMk (B.ι ≫ i.left) ?_, ?_⟩
  · change Smooth (B.ι ≫ T.hom)
    infer_instance
  · change LocallyOfFiniteType (B.ι ≫ T.hom)
    infer_instance
  · change QuasiCompact (B.ι ≫ T.hom)
    infer_instance
  · rw [Category.assoc, Over.w]
    rfl
  · change IsImmersion (B.ι ≫ i.left)
    infer_instance

variable {U V : Scheme.{u}}

private lemma cutSquare (j : U ⟶ X) (p : V ⟶ X) (h : Elementary j p)
    (B : X.Opens) (A : V.Opens)
    (keep : ∀ y : V, p y ∈ B → p y ∉ Set.range j → y ∈ A) :
    Elementary (pullback.snd j B.ι) (pullback.snd (A.ι ≫ p) B.ι) := by
  have := h.1
  have := h.2.1
  refine ⟨inferInstance, inferInstance, fun T _ t ht => ?_⟩
  let g := t ≫ B.ι
  have outside (z : T) : g z ∉ Set.range j := by
    specialize ht z
    rw [Scheme.Pullback.range_snd] at ht
    exact ht
  have := h.2.2 T g outside
  have iso : IsIso (pullback.snd A.ι (pullback.fst p g)) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply top_unique
    intro w _
    change w ∈ Set.range (pullback.snd A.ι (pullback.fst p g))
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    have eq : p (pullback.fst p g w) = g (pullback.snd p g w) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    apply keep
    · rw [eq]
      exact (t (pullback.snd p g w)).property
    · rw [eq]
      exact outside _
  have iso' : IsIso (pullback.snd (A.ι ≫ p) g) := by
    rw [← pullbackRightPullbackFstIso_inv_snd_snd p g A.ι]
    infer_instance
  rw [← pullbackLeftPullbackSndIso_hom_snd (A.ι ≫ p) B.ι t]
  infer_instance

private lemma imageBound [IsNoetherian Y] (f : Y ⟶ X) [Etale f]
    {r : ℕ} {O : Y.Opens} (h : D Y r O) {x : X}
    (hx : x ∈ closure (f '' (O : Set Y)ᶜ)) : Chain X r x := by
  obtain ⟨y, hy, e⟩ := closureImage f O.isOpen.isClosed_compl hx
  exact ((h y hy).map f).specialize e

theorem refinement : Specs.GeoVolumeTwo.MotDensity.refinement.{u} := by
  intro k _ X U V j p hx hu hv h n U₀ V₀ W₀ du dv dw
  have := noetherian hu
  have := noetherian hv
  have hn : IsNoetherian (pullback j.left p.left) :=
    noetherian (squares j p (𝟙 X) hx hu hv hx h).1
  have := h.1
  have := h.2.1
  let q := pullback.snd j.left p.left
  let Z := (W₀ : Set ↥(pullback j.left p.left))ᶜ
  let F := closure (j.left '' (U₀ : Set U.left)ᶜ)
  let G := closure (p.left '' (V₀ : Set V.left)ᶜ)
  let H := (Set.range j.left)ᶜ ∩ closure ((q ≫ p.left) '' Z)
  have closed : IsClosed (F ∪ G ∪ H) :=
    (isClosed_closure.union isClosed_closure).union
      (j.left.isOpenEmbedding.isOpen_range.isClosed_compl.inter isClosed_closure)
  let B : X.left.Opens := ⟨(F ∪ G ∪ H)ᶜ, closed.isOpen_compl⟩
  let A : V.left.Opens := ⟨(closure (q '' Z))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨B, A, ?_, partSm hx B, partSm hv A, cutSquare _ _ h B A ?_, ?_, ?_, ?_⟩
  · intro x he
    have bad : x ∈ F ∪ G ∪ H := of_not_not he
    rcases bad with (hf | hg) | ⟨hout, hc⟩
    · exact imageBound j.left du hf
    · exact imageBound p.left dv hg
    · obtain ⟨w, hw, e⟩ := closureImage (q ≫ p.left) W₀.isOpen.isClosed_compl hc
      refine ⟨_, e, fun eq => hout ?_, (dw w hw).map (q ≫ p.left)⟩
      refine ⟨pullback.fst j.left p.left w, ?_⟩
      rw [← Scheme.Hom.comp_apply, pullback.condition]
      exact eq
  · intro y hy outside lost
    apply hy
    right
    refine ⟨outside, ?_⟩
    have e : (q ≫ p.left) '' Z = p.left '' (q '' Z) := by
      rw [Set.image_image]
      rfl
    rw [e]
    exact image_closure_subset_closure_image p.left.continuous
      ⟨y, lost, rfl⟩
  · intro x hxb
    by_contra e
    exact hxb (.inl (.inl (subset_closure ⟨x, e, rfl⟩)))
  · intro y hyb _
    by_contra e
    exact hyb (.inl (.inr (subset_closure ⟨y, e, rfl⟩)))
  · intro w _ hw
    by_contra e
    exact hw (subset_closure ⟨w, e, rfl⟩)

end GeoVolumeTwo.MotDensity
