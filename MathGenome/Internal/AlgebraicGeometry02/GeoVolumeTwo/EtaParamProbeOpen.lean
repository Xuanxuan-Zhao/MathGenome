import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaParamProbeOpen
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.EtaBundleMatrix
universe u
noncomputable section
namespace GeoVolumeTwo.EtaParamProbeOpen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem affineTest {V W : Scheme.{u}} [IsAffine W]
    (O : TopologicalSpace.Opens (PrimeSpectrum Γ(V, ⊤))) (f : W ⟶ V) :
    (∀ a : PrimeSpectrum Γ(W, ⊤), PrimeSpectrum.comap f.appTop.hom a ∈ O) ↔
    ∀ w : W, f w ∈ V.toSpecΓ ⁻¹ᵁ (show (Spec Γ(V, ⊤)).Opens from O) := by
  have h (w : W) : PrimeSpectrum.comap f.appTop.hom (W.toSpecΓ w) = V.toSpecΓ (f w) :=
    congrArg (fun g : W ⟶ Spec Γ(V, ⊤) => g w) (Scheme.toSpecΓ_naturality f).symm
  constructor
  · intro H w
    change V.toSpecΓ (f w) ∈ O
    rw [← h]
    exact H _
  · intro H a
    obtain ⟨w,rfl⟩ := W.toSpecΓ.surjective a
    rw [h]
    exact H w

private theorem glue {X : Scheme.{u}} (B : Fin 2 → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ B i)
    (F : ∀ (V : Scheme.{u}), IsAffine V → ∀ (a : V ⟶ X) (i : Fin 2),
      (∀ v : V, a v ∈ B i) → Prop)
    (loc : ∀ (V : Scheme.{u}) (_ : IsAffine V) (a : V ⟶ X) (i : Fin 2)
        (_ : ∀ v : V, a v ∈ B i), ∃ O : V.Opens,
        ∀ W hW b j hj (f : W ⟶ V), f ≫ a = b →
          (F W hW b j hj ↔ ∀ w : W, f w ∈ O)) :
    ∃ S : X.Opens, ∀ V hV a i hi, F V hV a i hi ↔ ∀ v : V, a v ∈ S := by
  choose O test using loc
  let S : Set X := {x | ∃ (V : Scheme.{u}) (hV : IsAffine V) (a : V ⟶ X)
    (i : Fin 2) (hi : ∀ v : V, a v ∈ B i) (v : V), v ∈ O V hV a i hi ∧ a v = x}
  have mem (V : Scheme.{u}) (hV : IsAffine V) (a : V ⟶ X) (i : Fin 2)
      (hi : ∀ v : V, a v ∈ B i) (v : V) : a v ∈ S ↔ v ∈ O V hV a i hi := by
    refine ⟨?_, fun hv => ⟨V,hV,a,i,hi,v,hv,rfl⟩⟩
    rintro ⟨W,hW,b,j,hj,w,hw,e⟩
    obtain ⟨z,hz,hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := b) (g := a) w v e
    let Z := pullback b a
    let l := Z.fromSpecResidueField z
    let r := l ≫ pullback.fst b a
    let s := l ≫ pullback.snd b a
    have hr (u : Spec (Z.residueField z)) : r u = w := by
      change pullback.fst b a (Z.fromSpecResidueField z u) = w
      rw [Scheme.fromSpecResidueField_apply,hz]
    have hs (u : Spec (Z.residueField z)) : s u = v := by
      change pullback.snd b a (Z.fromSpecResidueField z u) = v
      rw [Scheme.fromSpecResidueField_apply,hz']
    have eq : s ≫ a = r ≫ b := by
      dsimp only [s,r]
      rw [Category.assoc, Category.assoc, pullback.condition]
    have inside (u : Spec (Z.residueField z)) : (r ≫ b) u ∈ B j := hj _
    have good := (test W hW b j hj _ inferInstance _ j inside r rfl).mpr
      (fun u => by rw [hr]; exact hw)
    have h := (test V hV a i hi _ inferInstance _ j inside s eq).mp good
    simpa only [hs] using h (IsLocalRing.closedPoint (Z.residueField z))
  have hS : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨R,a,ha,⟨v,hv⟩,sub⟩ := Scheme.exists_affine_mem_range_and_range_subset hi
    have h (w : Spec R) : a w ∈ B i := sub ⟨w,rfl⟩
    let U := O _ inferInstance a i h
    refine ⟨a '' (U : Set (Spec R)), ?_, a.isOpenEmbedding.isOpenMap _ U.isOpen,
      v, (mem _ inferInstance a i h v).mp (hv.symm ▸ hx), hv⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (mem _ inferInstance a i h w).mpr hw
  refine ⟨⟨S,hS⟩, fun V hV a i hi => ?_⟩
  rw [test V hV a i hi V hV a i hi (𝟙 V) (Category.id_comp _)]
  exact forall_congr' fun v => (mem V hV a i hi v).symm

/-- A condition open on affine chart tests and compatible across charts
holds on the entire projective fibre over an open of the parameter scheme. -/
theorem probeOpen : Specs.GeoVolumeTwo.EtaParamProbeOpen.probeOpen.{u} := by
  intro R _ _ C Y F loc
  let X := pullback (line R).hom Y.hom
  let p : X ⟶ (line R).left := pullback.fst _ _
  let q : X ⟶ Y.left := pullback.snd _ _
  have comm : p ≫ (line R).hom = q ≫ Y.hom := pullback.condition
  let B : Fin 2 → X.Opens := fun i => p ⁻¹ᵁ C.opens i
  have cover (x : X) : ∃ i, x ∈ B i := by
    have h : p x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact ⟨i,hi⟩
  have eqn {V : Scheme.{u}} (a : V ⟶ X) :
      (a ≫ p) ≫ (line R).hom = (a ≫ q) ≫ Y.hom := by
    rw [Category.assoc, comm, Category.assoc]
  let G := fun (V : Scheme.{u}) (hV : IsAffine V) (a : V ⟶ X) (i : Fin 2)
      (hi : ∀ v : V, a v ∈ B i) =>
    F V hV (a ≫ p) (a ≫ q) (eqn a) i (fun v _ => hi v)
  have localG (V : Scheme.{u}) (hV : IsAffine V) (a : V ⟶ X) (i : Fin 2)
      (hi : ∀ v : V, a v ∈ B i) : ∃ O : V.Opens,
        ∀ W hW b j hj (f : W ⟶ V), f ≫ a = b →
          (G W hW b j hj ↔ ∀ w : W, f w ∈ O) := by
    obtain ⟨O,H⟩ := loc V hV _ _ (eqn a) i (fun v _ => hi v)
    refine ⟨V.toSpecΓ ⁻¹ᵁ (show (Spec Γ(V, ⊤)).Opens from O), ?_⟩
    intro W hW b j hj f he
    exact (H W hW _ _ (eqn b) j (fun w _ => hj w) f
      (by rw [← Category.assoc,he]) (by rw [← Category.assoc,he])).trans (affineTest O f)
  obtain ⟨S,H⟩ := glue B cover G localG
  have test (V : Scheme.{u}) (hV : IsAffine V) (r : V ⟶ (line R).left) (t : V ⟶ Y.left)
      (e : r ≫ (line R).hom = t ≫ Y.hom) (i : Fin 2) (hi : ⊤ ≤ r ⁻¹ᵁ C.opens i)
      (a : V ⟶ X) (hp : a ≫ p = r) (hq : a ≫ q = t) :
      F V hV r t e i hi ↔ ∀ v : V, a v ∈ S := by
    subst r t
    exact H V hV a i (fun v => hi (show v ∈ (⊤ : V.Opens) from trivial))
  have : IsProper (line R).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : IsProper q := by unfold q; infer_instance
  let D : Set X := (S : Set X)ᶜ
  let A : Y.left.Opens := ⟨(q '' D)ᶜ, (q.isClosedMap D S.isOpen.isClosed_compl).isOpen_compl⟩
  let U : Over (Spec R) := Over.mk (A.ι ≫ Y.hom)
  let k : U ⟶ Y := Over.homMk A.ι rfl
  refine ⟨U,k,show IsOpenImmersion A.ι from inferInstance, ?_⟩
  intro T g
  constructor
  · rintro ⟨l,rfl⟩ V hV r b e i hi
    have w : r ≫ (line R).hom = (b ≫ (l ≫ k).left) ≫ Y.hom := by
      rw [Category.assoc, Over.w, e]
    let a : V ⟶ X := pullback.lift _ _ w
    apply (test V hV r _ w i hi a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).mpr
    intro v
    by_contra bad
    have hq : a ≫ q = b ≫ (l ≫ k).left := pullback.lift_snd _ _ _
    have hv : ((l.left (b v) : A.toScheme).1) ∈ A := (l.left (b v)).2
    exact hv ⟨a v,bad,congrArg (fun m : V ⟶ Y.left => m v) hq⟩
  · intro good
    have hr : Set.range g.left ⊆ Set.range A.ι := by
      rw [A.range_ι]
      rintro _ ⟨t,rfl⟩ ⟨x,hx,he⟩
      obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := g.left) x t he
      let W := pullback q g.left
      let l := W.fromSpecResidueField z
      let a := l ≫ pullback.fst q g.left
      let b := l ≫ pullback.snd q g.left
      have ha (v : Spec (W.residueField z)) : a v = x := by
        change pullback.fst q g.left (W.fromSpecResidueField z v) = x
        rw [Scheme.fromSpecResidueField_apply,hz]
      have hb : a ≫ q = b ≫ g.left := by
        dsimp only [a,b]
        rw [Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨i,hi⟩ := cover x
      have inside : ⊤ ≤ (a ≫ p) ⁻¹ᵁ C.opens i := by
        intro v _
        change a v ∈ B i
        rwa [ha]
      have e : (a ≫ p) ≫ (line R).hom = b ≫ T.hom := by
        rw [eqn, hb, Category.assoc, Over.w]
      have w : (a ≫ p) ≫ (line R).hom = (b ≫ g.left) ≫ Y.hom := by
        rw [eqn,hb]
      have h := (test _ inferInstance _ _ w i inside a rfl hb).mp
        (good _ inferInstance _ b e i inside) (IsLocalRing.closedPoint (W.residueField z))
      rw [ha] at h
      exact hx h
    let m := IsOpenImmersion.lift A.ι g.left hr
    have hm : m ≫ A.ι = g.left := IsOpenImmersion.lift_fac _ _ _
    have w : m ≫ U.hom = T.hom := by
      change m ≫ A.ι ≫ Y.hom = _
      rw [← Category.assoc, hm, Over.w]
    exact ⟨Over.homMk m w, Over.OverMorphism.ext hm⟩

end GeoVolumeTwo.EtaParamProbeOpen
