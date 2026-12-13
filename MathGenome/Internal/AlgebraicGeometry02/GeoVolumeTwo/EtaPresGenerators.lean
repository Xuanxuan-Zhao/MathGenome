import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresSections
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresGenerators
import Mathlib.CategoryTheory.Limits.Constructions.Filtered

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPresGenerators
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type u} (s : K → Finset (Discrete I))

/-- Finite lists of generators and relations containing the chosen support of each listed relation. -/
def Stage := {p : Finset (Discrete I) × Finset K // ∀ k ∈ p.2, s k ≤ p.1}
  deriving Preorder

namespace Stage
variable {s}
abbrev gens (a : Stage s) := a.val.1
abbrev rels (a : Stage s) := a.val.2

variable (s)
abbrev emptyRel (t : Finset (Discrete I)) : Stage s := ⟨(t, ∅), by simp⟩
abbrev single (k : K) : Stage s := ⟨(s k, {k}), by simp⟩
instance : Nonempty (Stage s) := ⟨emptyRel s ∅⟩
instance : IsDirectedOrder (Stage s) where
  directed a b := by
    classical
    refine ⟨⟨(a.gens ∪ b.gens, a.rels ∪ b.rels), ?_⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
    intro k h
    rcases Finset.mem_union.mp h with h|h
    · exact (a.property k h).trans Finset.subset_union_left
    · exact (b.property k h).trans Finset.subset_union_right
end Stage

variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C] [HasColimitsOfSize.{u,u} C]
  (G : I → C) (L : K → C)

abbrev sums := liftToFinsetObj (Discrete.functor G)

variable (r : ∀ k, L k ⟶ (sums G).obj (s k))

def inc {a b : Stage s} (f : a ⟶ b) : a.gens ⟶ b.gens :=
  homOfLE (leOfHom f).1

def row (a : Stage s) (k : a.rels) : L k ⟶ (sums G).obj a.gens :=
  r k ≫ (sums G).map (homOfLE (a.property k k.property))

abbrev matrix (a : Stage s) : (∐ fun k : a.rels => L k) ⟶ (sums G).obj a.gens :=
  Sigma.desc (row s G L r a)

abbrev piQ (a : Stage s) := cokernel.π (matrix s G L r a)

lemma kill (a : Stage s) (k : a.rels) :
    row s G L r a k ≫ piQ s G L r a = 0 := by
  have h := congrArg (Sigma.ι (fun k : a.rels => L k) k ≫ ·)
    (cokernel.condition (matrix s G L r a))
  simpa only [piQ, matrix, Sigma.ι_comp_desc_assoc, comp_zero] using h

def transQ {a b : Stage s} (f : a ⟶ b) :=
  cokernel.desc (matrix s G L r a) ((sums G).map (inc s f) ≫ piQ s G L r b) (by
    apply Sigma.hom_ext
    intro k
    let l : b.rels := ⟨k.val, (leOfHom f).2 k.property⟩
    unfold matrix
    rw [Sigma.ι_comp_desc_assoc, comp_zero, row, Category.assoc,
      ← Category.assoc ((sums G).map _), ← (sums G).map_comp]
    rw [show homOfLE (a.property k k.property) ≫ inc s f = homOfLE (b.property l l.property) from Subsingleton.elim _ _]
    have hh := kill s G L r b l
    rw [row, Category.assoc] at hh
    exact hh)

@[reassoc (attr := simp)]
lemma pi_trans {a b : Stage s} (f : a ⟶ b) :
    piQ s G L r a ≫ transQ s G L r f = (sums G).map (inc s f) ≫ piQ s G L r b :=
  cokernel.π_desc _ _ _

abbrev diagram : Stage s ⥤ C where
  obj a := cokernel (matrix s G L r a)
  map f := transQ s G L r f
  map_id a := by
    rw [← cancel_epi (piQ s G L r a), pi_trans, Category.comp_id,
      show inc s (𝟙 a) = 𝟙 _ from rfl, (sums G).map_id, Category.id_comp]
  map_comp f g := by
    rw [← cancel_epi (piQ s G L r _), pi_trans, pi_trans_assoc, pi_trans,
      ← Category.assoc, ← (sums G).map_comp]
    rfl

abbrev incl (t : Finset (Discrete I)) := (finiteSubcoproductsCocone G).ι.app t

variable {F : C} (p : ∐ G ⟶ F) (q : ∐ L ⟶ kernel p)
  (hr : ∀ k, r k ≫ incl G (s k) = Sigma.ι L k ≫ q ≫ kernel.ι p)

include hr in
lemma vanishes (a : Stage s) : matrix s G L r a ≫ incl G a.gens ≫ p = 0 := by
  apply Sigma.hom_ext
  intro k
  unfold matrix
  rw [Sigma.ι_comp_desc_assoc, comp_zero, row, Category.assoc]
  unfold incl
  rw [Cocone.w_assoc, ← Category.assoc, hr, Category.assoc, Category.assoc,
    kernel.condition, comp_zero, comp_zero]

def quotientCone (hr : ∀ k, r k ≫ incl G (s k) = Sigma.ι L k ≫ q ≫ kernel.ι p) :
    Cocone (diagram s G L r) where
  pt := F
  ι :=
    { app := fun a => cokernel.desc _ _ (vanishes s G L r p q hr a)
      naturality := by
        intro a b f
        dsimp only [diagram, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, ← cancel_epi (piQ s G L r a), pi_trans_assoc]
        unfold piQ incl
        rw [cokernel.π_desc, cokernel.π_desc, Cocone.w_assoc] }

variable (z : Cocone (diagram s G L r))
/-- The stages with no relations give a cocone on the finite subsums. -/
def restrict : Cocone (sums G) where
  pt := z.pt
  ι :=
    { app := fun t => piQ s G L r (Stage.emptyRel s t) ≫ z.ι.app _
      naturality := by
        intro t u f
        let h : Stage.emptyRel s t ⟶ Stage.emptyRel s u := homOfLE ⟨leOfHom f, le_rfl⟩
        have e := z.w h
        change transQ s G L r h ≫ _ = _ at e
        erw [Functor.const_obj_map, Category.comp_id, ← e, pi_trans_assoc]
        rfl }

def assemble : ∐ G ⟶ z.pt :=
  (isColimitFiniteSubproductsCocone G).desc (restrict s G L r z)

lemma fac (a : Stage s) : incl G a.gens ≫ assemble s G L r z =
    piQ s G L r a ≫ z.ι.app a := by
  unfold incl assemble
  rw [IsColimit.fac]
  let f : Stage.emptyRel s a.gens ⟶ a := homOfLE ⟨le_rfl, Finset.empty_subset _⟩
  have e := z.w f
  change transQ s G L r f ≫ _ = _ at e
  change piQ s G L r _ ≫ z.ι.app (Stage.emptyRel s a.gens) = _
  rw [← e, ← Category.assoc, pi_trans, show inc s f = 𝟙 a.gens from rfl,
    (sums G).map_id, Category.id_comp]

-- The stage with just one relation shows that the assembled map kills that relation.
include hr in
lemma killsKernel [Epi q] : kernel.ι p ≫ assemble s G L r z = 0 := by
  rw [← cancel_epi q, comp_zero]
  apply Sigma.hom_ext
  intro k
  let a := Stage.single s k
  let l : a.rels := ⟨k, Finset.mem_singleton_self k⟩
  rw [comp_zero, ← Category.assoc q, ← Category.assoc,
    ← hr, Category.assoc, fac s G L r z a, ← Category.assoc]
  have h := kill s G L r a l
  have he : homOfLE (a.property l l.property) = 𝟙 a.gens := rfl
  rw [row, he, (sums G).map_id, Category.comp_id] at h
  rw [show r k ≫ piQ s G L r a = 0 from h, zero_comp]

def universal [Epi p] [Epi q]
    (hr : ∀ k, r k ≫ incl G (s k) = Sigma.ι L k ≫ q ≫ kernel.ι p) :
    IsColimit (quotientCone s G L r p q hr) := by
  apply IsColimit.ofExistsUnique
  intro z
  refine ⟨Abelian.epiDesc p _ (killsKernel s G L r p q hr z), ?_, ?_⟩
  · intro a
    rw [← cancel_epi (piQ s G L r a)]
    dsimp only [quotientCone, piQ]
    erw [cokernel.π_desc_assoc, Category.assoc, Abelian.comp_epiDesc, fac]
  · intro m hm
    rw [← cancel_epi p, Abelian.comp_epiDesc]
    apply (isColimitFiniteSubproductsCocone G).hom_ext
    intro t
    let a := Stage.emptyRel s t
    change incl G a.gens ≫ p ≫ m = incl G a.gens ≫ assemble s G L r z
    rw [fac, ← hm a]
    dsimp only [quotientCone, piQ]
    erw [cokernel.π_desc_assoc, Category.assoc]


variable [LocallySmall.{u} C] {W : Type u} (P : W → C)
  (detect : ∀ {M Y : C} (f g : M ⟶ Y), (∀ i (b : P i ⟶ M), b ≫ f = b ≫ g) → f = g)

include detect in
omit [Abelian C] in
lemma cover (M : C) :
    ∃ (A : Type u) (U : A → W) (f : (∐ fun i => P (U i)) ⟶ M), Epi f := by
  let A := Σ i : W, Shrink.{u} (P i ⟶ M)
  let U : A → W := fun i => i.1
  let a : ∀ i : A, P (U i) ⟶ M := fun i => (equivShrink _).symm i.2
  refine ⟨A, U, Sigma.desc a, ⟨?_⟩⟩
  intro Y f g h
  apply detect f g
  intro V b
  let i : A := ⟨V, equivShrink _ b⟩
  have hi := congrArg (Sigma.ι (fun i => P (U i)) i ≫ ·) h
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc,
    show a i = b from (equivShrink _).symm_apply_apply _] at hi
  exact hi

include detect in
/-- A small separating family of finitely presentable objects gives presentations
by finite sums up to filtered colimits in a cocomplete locally small abelian category. -/
theorem finiteStages (compact : ∀ i, IsFinitelyPresentable.{u} (P i)) (M : C) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ C) (c : Cocone D),
      (∀ j, ∃ (n m : ℕ) (U : Fin n → W) (V : Fin m → W)
        (A : Cofan (fun i => P (U i))) (B : Cofan (fun i => P (V i)))
        (_ : IsColimit A) (_ : IsColimit B)
        (d : A.pt ⟶ B.pt) (q : B.pt ⟶ D.obj j) (h : d ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q h))) ∧
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ M) := by
  obtain ⟨A, U, f, hf⟩ := cover P detect M
  obtain ⟨B, V, g, hg⟩ := cover P detect (kernel f)
  let G' : A → C := fun i => P (U i)
  let L' : B → C := fun k => P (V k)
  have factor (k : B) : ∃ (t : Finset (Discrete A)) (b : L' k ⟶ (sums G').obj t),
      b ≫ incl G' t = Sigma.ι L' k ≫ g ≫ kernel.ι f := by
    have : IsFinitelyPresentable.{u} (L' k) := compact (V k)
    exact IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitFiniteSubproductsCocone G') (Sigma.ι L' k ≫ g ≫ kernel.ι f)
  choose t b hb using factor
  refine ⟨Stage t, inferInstance, inferInstance, diagram t G' L' b,
    quotientCone t G' L' b f g hb, ?_, ⟨universal t G' L' b f g hb⟩, ⟨Iso.refl _⟩⟩
  intro a
  let e := (Fintype.equivFin a.rels).symm
  let d := (Fintype.equivFin a.gens).symm
  let H : a.rels → C := fun i => L' i
  let N : a.gens → C := fun i => G' i.val.as
  let c := Cofan.mk _ (Sigma.ι H)
  let w := Cofan.mk _ (Sigma.ι N)
  refine ⟨_, _, (fun i => V (e i)), (fun i => U (d i).val.as),
    Cofan.mk c.pt (fun i => c.inj (e i)), Cofan.mk w.pt (fun i => w.inj (d i)),
    (Cofan.isColimitEquivOfEquiv e c) (coproductIsCoproduct H),
    (Cofan.isColimitEquivOfEquiv d w) (coproductIsCoproduct N),
    matrix t G' L' b a, piQ t G' L' b a, cokernel.condition _, ⟨cokernelIsCokernel _⟩⟩

section Sheaves
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

abbrev affineObj (U : X.AffineEtale) := (Scheme.AffineEtale.Spec X).obj U

lemma affine (U : X.AffineEtale) : IsAffine (affineObj U).left := by
  change IsAffine (Spec U.left.unop)
  infer_instance

lemma good (U : X.AffineEtale) : qcqs X (affineObj U) := by
  have := affine U
  exact ⟨inferInstance, inferInstance⟩

abbrev gen (R : Type u) [CommRing R] (U : X.AffineEtale) := free R (affineObj U)

def genIso (R : Type u) [CommRing R] {U V : X.AffineEtale} (e : U ≅ V) :
    gen R U ≅ gen R V :=
  (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).mapIso
    (Functor.isoWhiskerRight (yoneda.mapIso ((Scheme.AffineEtale.Spec X).mapIso e)) (ModuleCat.free R))

end Sheaves

private theorem generate (sm : Specs.GeoVolumeTwo.EtaBasis.affineSmall.{u})
    (ab : Specs.GeoVolumeTwo.EtaBasis.abelianStructure.{u})
    (detect : Specs.GeoVolumeTwo.EtaBasis.generatorsMod.{u})
    (compact : Specs.GeoVolumeTwo.EtaPresSections.compactFree.{u}) :
    Specs.GeoVolumeTwo.EtaPresGenerators.generation.{u} := by
  intro X _ _ R _ M
  have := sm X
  have := (ab X R).2.2.1
  have : LocallySmall.{u} (ModSheaf X R) := IsGrothendieckAbelian.locallySmall
  have : HasColimitsOfSize.{u,u} (ModSheaf X R) := IsGrothendieckAbelian.hasColimits _

  let E := equivSmallModel.{u} X.AffineEtale
  let P' : SmallModel.{u} X.AffineEtale → ModSheaf X R := fun i => gen R (E.inverse.obj i)
  have hdet {N Y : ModSheaf X R} (f g : N ⟶ Y)
      (h : ∀ i (b : P' i ⟶ N), b ≫ f = b ≫ g) : f = g := by
    apply detect X R N Y f g
    intro V b
    let e := genIso R (E.unitIso.app V)
    have hi := h (E.functor.obj V) (e.inv ≫ b)
    rw [Category.assoc, Category.assoc] at hi
    exact (cancel_epi e.inv).mp hi
  obtain ⟨J, jcat, jf, D, c, hp, hc, he⟩ :=
    finiteStages P' hdet (fun i => compact X R _ (good (E.inverse.obj i))) M
  refine ⟨J, jcat, jf, D, c, ?_, hc, he⟩
  intro j
  obtain ⟨n,m,U,V,A,B,ha,hb,d,q,h,hq⟩ := hp j
  exact ⟨n, m, fun i => affineObj (E.inverse.obj (U i)),
    fun i => affineObj (E.inverse.obj (V i)), fun _ => affine _, fun _ => good _,
    fun _ => affine _, fun _ => good _, A, B, ha, hb, d, q, h, hq⟩


theorem generation : Specs.GeoVolumeTwo.EtaPresGenerators.generation.{u} :=
  generate EtaBasis.affineSmall EtaBasis.abelianStructure EtaBasis.generatorsMod
    EtaPresSections.compactFree

end GeoVolumeTwo.EtaPresGenerators
