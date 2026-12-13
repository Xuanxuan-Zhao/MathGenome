import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SUR06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BIR01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ChainNormal
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.SUR06
open Toric ConeDual
universe u
open SUR06Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {N : Type u} [AddCommGroup N] {S T F : Set (RealSpace N)}
  {k : Type u} [Field k] {Γ : Set (Set (RealSpace N))}

lemma finiteFaces (hs : RationalPolyhedral S) : {T | FaceOf T S}.Finite := by
  obtain ⟨r,v,rfl⟩ := hs
  let code := fun T : Set (RealSpace N) => {i | toReal N (v i) ∈ T}
  have sub {A B : Set (RealSpace N)} (ha : FaceOf A (positiveSpan v))
      (hb : FaceOf B (positiveSpan v)) (he : code A = code B) : A ⊆ B := by
    intro x hx
    obtain ⟨a,hn,rfl⟩ := faceSub ha hx
    have c := (genPrimal (faceGen ⟨_,v,rfl⟩ hb)).closed
    apply c.sum
    intro i _
    by_cases hi : a i = 0
    · simpa [hi] using c.zero
    apply c.scale (hn i)
    change i ∈ code B
    rw [← he]
    exact IndexDrop.faceCoeff ha hn hx hi
  exact Set.Finite.of_injOn (f := code) (Set.mapsTo_univ _ _)
    (fun _ ha _ hb e => Set.Subset.antisymm (sub ha hb e) (sub hb ha e.symm))
    (Set.toFinite _)

/-- A nonzero point in a cone of dimension at most one generates it.
In particular a subdivision has to retain that cone. -/
lemma smallCone (hl : IsLattice N) (hs : IsCone S) (hd : coneDim S ≤ 1)
    (ht : RationalPolyhedral T) (inc : T ⊆ S) {x} (hx : x ∈ T) (hne : x ≠ 0) :
    T = S := by
  obtain ⟨hf,hfr⟩ := hl
  have : FiniteDimensional ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  have eq : Submodule.span ℝ {x} = Submodule.span ℝ S := by
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (inc hx)))
    rw [finrank_span_singleton hne]
    exact hd
  refine Set.Subset.antisymm inc fun y hy => ?_
  have mem : y ∈ Submodule.span ℝ {x} := eq.symm ▸ Submodule.subset_span hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp mem
  rcases le_total 0 t with ht0|ht0
  · exact (genPrimal ht).closed.scale ht0 hx
  have neg : -(t • x) ∈ S := by
    rw [← neg_smul]
    exact (genPrimal hs.1).closed.scale (neg_nonneg.mpr ht0) (inc hx)
  rw [hs.2 _ hy neg]
  exact (genPrimal ht).closed.zero

lemma zeroOrPoint (ht : RationalPolyhedral T) : T = {0} ∨ ∃ x ∈ T, x ≠ 0 := by
  by_cases h : ∃ x ∈ T, x ≠ 0
  · exact .inr h
  exact .inl (Set.Subset.antisymm (fun x hx => by
    exact show x = 0 from Classical.byContradiction fun hn => h ⟨x,hx,hn⟩)
    (Set.singleton_subset_iff.mpr (genPrimal ht).closed.zero))

lemma faceCone (hs : IsCone S) (h : FaceOf T S) : IsCone T :=
  ⟨faceGen hs.1 h, fun x hx hn => hs.2 x (faceSub h hx) (faceSub h hn)⟩

lemma interFace (h : T ⊆ S) (g : FaceOf F S) : FaceOf (T ∩ F) T := by
  obtain ⟨m,hm,rfl⟩ := g
  exact ⟨m,fun x hx => hm x (h hx), Set.ext fun x =>
    ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,h hx.1,hx.2⟩⟩⟩

lemma affineFan (hl : IsLattice N) (hs : IsCone S) (hd : coneDim S = 2) :
    IsFan {T | FaceOf T S} := by
  have hz : FaceOf {0} S := by
    obtain ⟨m,hm,he⟩ := positiveModLines hl hs.1
    refine ⟨extendCharacter N m,hm,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro rfl
      exact ⟨(genPrimal hs.1).closed.zero,map_zero _⟩
    · exact fun hx => hs.2 _ hx.1 (he x hx.1 hx.2)
  refine ⟨hl,⟨finiteFaces hs.1,fun _ h => faceCone hs h,?_,?_⟩,hz⟩
  · intro T ht F hf
    by_cases eq : T = S
    · subst T; exact hf
    have d := StarStep.strictDim hl ht eq
    have ct := faceCone hs ht
    have cf := faceCone ct hf
    rcases zeroOrPoint cf.1 with e|⟨x,hx,hn⟩
    · subst F; exact hz
    rw [smallCone hl ct (by omega) cf.1 (faceSub hf) hx hn]
    exact ht
  · intro T ht F hf
    exact ⟨interFace (faceSub ht) hf, by rw [Set.inter_comm]; exact interFace (faceSub hf) ht⟩

lemma retained (h : IsFan {T | FaceOf T S}) (hd : coneDim S = 2)
    (g : IsFan Γ) (sub : Subdivides Γ {T | FaceOf T S})
    (ht : FaceOf T S) (hne : T ≠ S) : T ∈ Γ := by
  have d := StarStep.strictDim h.1 ht hne
  have ct := h.2.1.2.1 T ht
  rcases zeroOrPoint ct.1 with e|⟨x,hx,hn⟩
  · rw [e]; exact g.2.2
  obtain ⟨F,hf,inc,mem⟩ := sub.2 T ht x hx
  rw [← smallCone h.1 ct (by omega) (g.2.1.2.1 F hf).1 inc mem hn]
  exact hf

lemma projectiveFromTop {X Y : Scheme.{u}} (p : X ⟶ Y)
    (hp : ClassicallyProjective (p ∣_ ⊤)) : ClassicallyProjective p := by
  have hi : IsIso (p ⁻¹ᵁ ⊤).ι := by
    rw [Scheme.Hom.preimage_top, ← Scheme.topIso_hom]
    infer_instance
  have hj : IsIso (⊤ : Y.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
  have sq : IsPullback (inv (p ⁻¹ᵁ ⊤).ι) p (p ∣_ ⊤) (inv (⊤ : Y.Opens).ι) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [← cancel_mono (⊤ : Y.Opens).ι, Category.assoc, morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact SchemeFoundations.ProjectiveMorphismCalculus.classicallyProjective_baseChange sq hp

lemma assemble (A : Model k Γ) (B : Model k {T | FaceOf T S})
    (p : A.X.left ⟶ B.X.left) (sub : Subdivides Γ {T | FaceOf T S})
    (sm : Smooth A.X.hom) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (bir : A.embedding.left ≫ p = B.embedding.left) (proper : IsProper p)
    (proj : ∀ U : B.X.left.affineOpens, ClassicallyProjective (p ∣_ U.1))
    (keep : ∀ T (h : FaceOf T S), T ≠ S → ∃ t : T ∈ Γ,
      IsPullback (A.j T t) (𝟙 (chartSpec k T)) p (B.j T h)) :
    Resolved A B p := by
  have iso : IsIso (B.j S (selfFace _)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective,surjective_iff]
    refine ⟨B.immersion _ _,fun x => ?_⟩
    obtain ⟨T,t,y,rfl⟩ := B.covers x
    change FaceOf T S at t
    exact ⟨faceMap k (faceSub t) y,congrArg (fun f : chartSpec k T ⟶ B.X.left => f y)
      (B.restrict _ (selfFace _) _ t (faceSub t))⟩
  have aff : IsAffine B.X.left := IsAffine.of_isIso (inv (B.j S (selfFace _)))
  obtain ⟨i,hi⟩ := ToricOrbits.strata B
  have cover (x : B.X.left) : x ∉ Set.range (i S (selfFace _)).left ↔
      ∃ T, ∃ h : FaceOf T S, T ≠ S ∧ x ∈ Set.range (B.j T h) := by
    constructor
    · intro hx
      obtain ⟨⟨T,ht⟩,mem,_⟩ := hi.1 x
      refine ⟨T,ht,?_, (hi.2 T ht).2.1 T ht x mem |>.mpr (Set.Subset.rfl)⟩
      intro e
      subst T
      exact hx mem
    · rintro ⟨T,ht,ne,mem⟩ h
      exact ne (Set.Subset.antisymm (faceSub ht)
        (((hi.2 S (selfFace _)).2.1 T ht x h).mp mem))
  refine ⟨sub,sm,hp,bir,proper,aff,projectiveFromTop p (proj ⟨⊤,isAffineOpen_top _⟩),
    selfFace _,iso,i,hi,?_,?_⟩
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨T,ht,ne,mem⟩ := (cover x).mp hx
    have := B.immersion T ht
    exact ⟨Set.range (B.j T ht),fun y hy => (cover y).mpr ⟨T,ht,ne,hy⟩,
      (B.j T ht).isOpenEmbedding.isOpen_range,mem⟩
  · intro x
    rw [cover]
    constructor
    · rintro ⟨T,h,ne,mem⟩
      obtain ⟨t,pb⟩ := keep T h ne
      exact ⟨T,t,h,ne,mem,pb⟩
    · rintro ⟨T,_,h,ne,mem,_⟩
      exact ⟨T,h,ne,mem⟩

theorem surface : SUR06Spec.surface.{u} := by
  intro k N _ _ hl _ S hs hd
  have fan := affineFan hl hs hd
  obtain ⟨B⟩ := ToricCharts.construction k fan
  obtain ⟨Γ,A,p,sub,reg,sm,hp,proper,bir,_,proj,unch⟩ := BIR01.resolution B
  refine ⟨Γ,A,B,p,assemble A B p sub sm hp bir proper proj ?_⟩
  intro T ht ne
  exact unch T ht (reg T (retained fan hd A.fan sub ht ne))

open Chain

lemma uniquePresentation {r : ℕ} {f : P k →ₐ[k] R k r} (hf : Presentation k r f) :
    f = ChainFan.poly k r := by
  have h := ChainFan.present k r
  apply MvPolynomial.algHom_ext
  intro i
  apply inclusion_injective k _
  fin_cases i
  · exact hf.1.trans h.1.symm
  · exact hf.2.1.trans h.2.1.symm
  · exact hf.2.2.1.trans h.2.2.1.symm

lemma uniqueCoordinates {i : ℕ} (c d : Coordinates k i) : c = d := by
  have he : c.e.toAlgHom = d.e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    apply inclusion_injective k _
    fin_cases j
    · exact c.first.trans d.first.symm
    · exact c.second.trans d.second.symm
  have eq : c.e = d.e := AlgEquiv.ext fun x => DFunLike.congr_fun he x
  cases c
  cases d
  cases eq
  rfl

theorem hypersurface : SUR06Spec.hypersurface.{u} := by
  intro k _ r hr
  obtain ⟨f,hf,⟨A,B,p,hp,sm,proper,proj,_,cov,_⟩,c,axes,deg⟩ :=
    ChainNormal.normalDegree k r hr
  have ef := uniquePresentation hf
  subst f
  have ec : c = ChainFan.coords k := funext fun i => uniqueCoordinates _ _
  subst c
  have pos : 0 < r := by omega
  obtain ⟨sub,_,props⟩ := StarProjective.projective A B (ChainFan.sequence pos).1
  obtain ⟨_,bir,_,_,unch⟩ := props p hp
  refine ⟨A,B,p,assemble A B p sub sm hp bir proper proj ?_,cov,_,hf,_,axes,
    ?_,fun j i n F l h => ChainFan.componentIdeals k j l h,deg⟩
  · intro T ht ne
    have t : T ∈ chain r := by
      rcases ChainFan.faces ht with e|e|e|e
      · rw [e]; exact A.fan.2.2
      · rw [e]; exact ⟨0,pos,ChainFan.faceL (by omega)⟩
      · rw [e]
        refine ⟨r-1,by omega,?_⟩
        rw [plane,Nat.sub_add_cancel (by omega : 1 ≤ r)]
        exact ChainFan.faceR (by omega)
      · exact (ne e).elim
    exact ⟨t,unch T ht t⟩
  · intro i hi
    exact ⟨ChainFan.planeSub hi,⟨i,hi,selfFace _⟩,selfFace _,
      ChainFan.chartMap k A B p hp hi, ChainFan.exceptionalFiber k hr hi⟩

end GeoVolumeTwo.SUR06
