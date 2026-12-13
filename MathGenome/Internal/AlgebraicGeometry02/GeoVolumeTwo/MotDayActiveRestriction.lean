import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayActiveRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative
open Mot SSet MotKan CategoryTheory.Limits
variable {T V : SSet.{v}}

/-- Change the endpoint by a path pointing back to the old endpoint.
The path is stationary on the subcomplex, and the entire original homotopy
there is retained. -/
lemma changeTarget [V.KanComplex] (D : T.Subcomplex) (K L : T ⊗ Δ[1] ⟶ V)
    (e : ι₁ ≫ L = ι₁ ≫ K)
    (h : (D.ι ▷ Δ[1]) ≫ L = fst _ _ ≫ D.ι ≫ ι₁ ≫ K) :
    ∃ R : T ⊗ Δ[1] ⟶ V, ι₀ ≫ R = ι₀ ≫ K ∧ ι₁ ≫ R = ι₀ ≫ L ∧
      (D.ι ▷ Δ[1]) ≫ R = (D.ι ▷ Δ[1]) ≫ K := by
  let B := SSet.boundary.{v} 1
  let U := D.unionProd B
  let j := Subcomplex.unionProd.ι₁ D B
  let k := Subcomplex.unionProd.ι₂ D B
  let po := Subcomplex.unionProd.isPushout D B
  let sq := po.map (tensorRight Δ[1])
  let a := interchange T ≫ both (fst _ _ ≫ ι₀ ≫ K) L
  let b := fst ((D : SSet) ⊗ Δ[1]) Δ[1] ≫ (D.ι ▷ Δ[1]) ≫ K
  have w : ((D.ι ▷ (B : SSet)) ▷ Δ[1]) ≫ a = (((D : SSet) ◁ B.ι) ▷ Δ[1]) ≫ b := by
    apply sideExt
    · rfl
    · exact h
  let z := sq.desc _ _ w
  have zj : (j ▷ Δ[1]) ≫ z = a := sq.inl_desc _ _ w
  have zk : (k ▷ Δ[1]) ≫ z = b := sq.inr_desc _ _ w
  have hz : ι₁ ≫ z = U.ι ≫ K := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,zj]
      exact both_ext rfl e
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,zk]
      rfl
  obtain ⟨M,_,m,_⟩ := prism U (terminal.from V) 1 K z (terminal.from _)
    (by simp) (by simp) hz
  refine ⟨ι₀ ≫ M,?_,?_,?_⟩
  · change (ins T 0 ≫ j ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,zj]
    rfl
  · change (ins T 1 ≫ j ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,zj]
    rfl
  · change (k ≫ U.ι) ≫ ι₀ ≫ M = _
    rw [Category.assoc,← ι₀_comp_assoc,m,← ι₀_comp_assoc,zk]
    rfl

open Mot.SmallCategories Invariance MotMappingCore
variable {A B : SSet.{v}}

/-- Extend the given path first, then correct its target relative to the rim. -/
theorem liftToComposite [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (D : T.Subcomplex)
    (a : D.toSSet ⟶ (core A).toSSet) (b : T ⟶ (core B).toSSet)
    (H : D.toSSet ⊗ Δ[1] ⟶ (core B).toSSet)
    (s : ι₀ ≫ H = D.ι ≫ b) (t : ι₁ ≫ H = a ≫ Core.induced p) :
    ∃ (d : T ⟶ (core A).toSSet) (K : T ⊗ Δ[1] ⟶ (core B).toSSet),
      D.ι ≫ d = a ∧ (D.ι ▷ Δ[1]) ≫ K = H ∧ ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ Core.induced p := by
  have : (core B).toSSet.KanComplex := coreKan
  obtain ⟨W,w₀,w,_⟩ := prism D (terminal.from (core B).toSSet) 0 b H
    (terminal.from _) (by simp) (by simp) s
  have w₁ : D.ι ≫ ι₁ ≫ W = a ≫ Core.induced p := by
    rw [← ι₁_comp_assoc,w,t]
  let h := curry (snd (Δ[1] : SSet.{v}) D.toSSet ≫ a ≫ Core.induced p)
  have e (i : Fin 2) : h ≫ evalAt _ 1 i = a ≫ Core.induced p := by
    unfold h
    rw [← end_uncurry,uncurry_curry]
    rfl
  obtain ⟨d,L,da,lh,l₀,l₁⟩ := liftComparison hp D.ι a (ι₁ ≫ W) h (e 0)
    ((e 1).trans w₁.symm)
  let J := (β_ T Δ[1]).hom ≫ uncurry L
  have jl : ι₀ ≫ J = d ≫ Core.induced p := (end_uncurry L 0).trans l₀
  have jr : ι₁ ≫ J = ι₁ ≫ W := (end_uncurry L 1).trans l₁
  have rel : (D.ι ▷ Δ[1]) ≫ J = fst _ _ ≫ D.ι ≫ ι₁ ≫ W := by
    unfold J
    rw [← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc,
      ← uncurry_natural_left,lh]
    unfold h
    rw [uncurry_curry,w₁]
    rfl
  obtain ⟨K,k₀,k₁,kw⟩ := changeTarget D W J jr rel
  exact ⟨d,K,da,kw.trans w,k₀.trans w₀,k₁.trans jl⟩

end GeoVolumeTwo.MotDay.Restriction.Relative

namespace GeoVolumeTwo.MotDay.Restriction.Active
open Mot Mot.Day Mot.SmallCategories MotYonedaFree MotYonedaFree.Transport
open SSet Operations Transitions Invariance MotMappingCore.Pointwise
variable {G F E : SymmetricMonoidal.{v}} {D P T A B : SSet.{v}} {n : ℕ}

lemma linearCongr [D.Quasicategory] {a b : power P n ⟶ D}
    (w : NaturallyEquivalent a b) (h : Linear.{u,v} a) : Linear.{u,v} b :=
  fun i z s t => preservesNatural (preNat w z) (h i z s t)

abbrev part (G : SymmetricMonoidal.{v}) (D : SSet.{v}) (n : ℕ) :=
  fullPart (Mapping (value G.val n) D) (condition.{u,v} G D n)

lemma readPre {C : SSet.{v}} (p : A ⟶ B) (x : Vertex (Mapping B C)) :
    unname (((MonoidalClosed.pre p).app C).app _ x) = p ≫ unname x := by
  rw [← namedUnname x,namedPre,unnameNamed,unnameNamed]

def read (G : SymmetricMonoidal.{v}) (D : SSet.{v}) (n : ℕ) :
    (part.{u,v} G D n).toSSet ⟶ (operations.{u,v} (value G.val 1) D n).toSSet :=
  intoPart ((part.{u,v} G D n).ι ≫ (MonoidalClosed.pre (chart G n)).app D) (by
    intro x
    apply (Substitution.admissibleLinear _).mpr
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,readPre]
    exact onPart (P := condition.{u,v} G D n) x)

def write (G : SymmetricMonoidal.{v}) (D : SSet.{v}) [D.Quasicategory] (n : ℕ) :
    (operations.{u,v} (value G.val 1) D n).toSSet ⟶ (part.{u,v} G D n).toSSet :=
  intoPart ((operations.{u,v} (value G.val 1) D n).ι ≫
    (MonoidalClosed.pre (segalMap G.val n)).app D) (by
      intro x
      unfold condition
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,readPre,← Category.assoc]
      have h := postNat (chartRight G n) (unname x.val)
      rw [Category.id_comp] at h
      exact linearCongr (rev h) ((Substitution.admissibleLinear _).mp (onPart x)))

/-- The two chart composites are equivalences to the respective identities.
Fullness lets us reflect those comparisons into the multilinear subcategories. -/
lemma writeEquivalence (G : SymmetricMonoidal.{v}) (D : SSet.{v}) [D.Quasicategory] (n : ℕ) :
    CategoricalEquivalence (write.{u,v} G D n) := by
  refine ⟨read G D n,?_,?_⟩
  · let i := (operations.{u,v} (value G.val 1) D n).ι
    apply reflectNatural (fullSub (admissible.{u,v} (value G.val 1) D n))
    have h := preNat (preEquiv (chartRight G n) D) i
    rw [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app,Category.comp_id] at h
    exact h
  · let i := (part.{u,v} G D n).ι
    apply reflectNatural (fullSub (condition.{u,v} G D n))
    have h := preNat (preEquiv (chartLeft G n) D) i
    rw [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app,Category.comp_id] at h
    exact h

def restrictAt (G : SymmetricMonoidal.{v}) (D : SSet.{v}) {n : ℕ}
    (a : A ⟶ value G.val n) :=
  (part.{u,v} G D n).ι ≫ (MonoidalClosed.pre a).app D

/-- Multilinear restriction in the original Segal fibres, along the
actual arity component of the given strong map. -/
theorem restrictionEquivalence [D.Quasicategory] {j : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hy : CategoricalEquivalence (restriction.{u,v} f D n))
    {a : value F.val n ⟶ value G.val n}
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a) :
    CategoricalEquivalence (restrictAt.{u,v} G D a) := by
  obtain ⟨c,hc,coord,_⟩ := strongComparison j f hj
  have eq := coord n
  rw [Unary.uniqueRealization (hc n) ha] at eq
  have h := preNat (preEquiv (rev eq) D) (operations.{u,v} (value G.val 1) D n).ι
  simp only [pre_map,NatTrans.comp_app] at h
  have hw : CategoricalEquivalence (write.{u,v} G D n ≫ restrictAt.{u,v} G D a) := by
    have hcomp := catComp hy (catPre (F.property n) D)
    exact changeMap h hcomp
  obtain ⟨r,l,t⟩ := writeEquivalence.{u,v} G D n
  have k := postNat t (restrictAt.{u,v} G D a)
  rw [Category.assoc,Category.id_comp] at k
  exact changeMap k (catComp ⟨_,t,l⟩ hw)

open SSet.HomotopyCategory

/-- The inverse of an equivalence between selected objects also lies in the full part. -/
lemma fullGood [B.Quasicategory] (P : Vertex B → Prop)
    {x y : Vertex (fullPart B P).toSSet} (e : Edge x y)
    (h : Good ((fullPart B P).ι.app _ e.edge)) : Good e.edge := by
  let i := (fullPart B P).ι
  have : IsIso (homMk (e.map i)) := (good_iff (e.map i)).mp h
  obtain ⟨a,ha⟩ := representative (inv (homMk (e.map i)))
  obtain ⟨d,hd⟩ := Invariance.liftEdge (fullSub P) a
  apply (good_iff e).mpr
  exact ⟨homMk d,liftRelation (fullSub P) e d (by erw [hd,ha,IsIso.hom_inv_id]),
    liftRelation (fullSub P) d e (by erw [hd,ha,IsIso.inv_hom_id])⟩

lemma inCore [B.Quasicategory] (P : Vertex B → Prop)
    (a : T ⟶ (core B).toSSet) (h : ∀ t : Vertex T, P (a.app _ t).val) :
    ∃ d : T ⟶ (core (fullPart B P).toSSet).toSSet, d ≫ Core.induced (fullPart B P).ι = a := by
  let r := intoPart (P := P) (a ≫ (core B).ι) h
  have hr (e : T _⦋1⦌) : Good (r.app _ e) :=
    fullGood P (Edge.mk' (r.app _ e)) (Invariance.coreGood (a.app _ e))
  exact ⟨Invariance.factor r hr,rfl⟩

/-- The comparison is prescribed on the actual rim in the original
mapping core. No auxiliary slot comparison or deformation of the rim
to a strict chart model is required for an active one-output chain. -/
theorem extend [D.Quasicategory] {j : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hy : CategoricalEquivalence (restriction.{u,v} f D n))
    {a : value F.val n ⟶ value G.val n}
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a)
    (S : T.Subcomplex) (r : S.toSSet ⟶ space (value G.val n) D)
    (hr : ∀ x : Vertex S.toSSet, condition.{u,v} G D n (r.app _ x).val)
    (b : T ⟶ space (value F.val n) D)
    (H : S.toSSet ⊗ Δ[1] ⟶ space (value F.val n) D)
    (s : ι₀ ≫ H = S.ι ≫ b) (t : ι₁ ≫ H = r ≫ pull D a) :
    ∃ (d : T ⟶ space (value G.val n) D) (K : T ⊗ Δ[1] ⟶ space (value F.val n) D),
      S.ι ≫ d = r ∧ (S.ι ▷ Δ[1]) ≫ K = H ∧ ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ pull D a ∧
      ∀ x : Vertex T, condition.{u,v} G D n (d.app _ x).val := by
  obtain ⟨l,hl⟩ := inCore _ r hr
  have : (part.{u,v} G D n).toSSet.Quasicategory := fullQuasi _
  obtain ⟨d,K,dl,kH,k₀,k₁⟩ := Relative.liftToComposite
    (restrictionEquivalence hj hy ha) S l b H s (by rw [t,← hl]; rfl)
  exact ⟨d ≫ Core.induced (part.{u,v} G D n).ι,K,by rw [← Category.assoc,dl,hl],
    kH,k₀,k₁,fun x => onPart (P := condition.{u,v} G D n) (d.app _ x).val⟩

lemma modelLinear {j : Vertex (strong F G)} {b : Vertex (strong F E)}
    {f : value F.val 1 ⟶ value G.val 1} {p : value G.val 1 ⟶ value E.val 1}
    (m : Unary.Models.{u,v} j f b p) (n : ℕ) :
    condition.{u,v} G (value E.val 1) n
      (Named (Unary.extensionModel (G := G) E p (collapse n))) := by
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  have e := (m.2.2.2.2.2.1 (collapse n) (some : Fin 1 → Option (Fin 1))).1
  have z := chain e (preNat m.2.2.2.2.1 (move G.val (collapse n)))
  have r := preNat z (chart G n)
  rw [← Category.assoc (chart G n) (move G.val (collapse n))] at r
  unfold condition
  rw [unnameNamed]
  exact linearCongr (rev (chain r (m.2.2.2.1 n))) (m.2.2.1 n)

end GeoVolumeTwo.MotDay.Restriction.Active
