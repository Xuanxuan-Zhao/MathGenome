import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiAffineCuts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
namespace GeoVolumeTwo.Betti.DiagonalGerm
open Fundamental GeoVolumeTwo.Betti.Dual Rational Comparison

variable {X U V : Variety} {n : ℕ}
def locus (f : full U ⟶ full X) (g : full V ⟶ full X) : Cap.Data :=
  ⟨(box (full U) (full V)).space, {z | g.map z.2 = f.map z.1},
    (box (full U) (full V)).unionPair.subspace⟩

def back (f : full U ⟶ full X) (g : full V ⟶ full X) :
    Cap.co (locus f g) ⟶ Thom.diag (Points X) :=
  ⟨(boxMap f g).map, fun _ h => h⟩

section Coordinates
variable {W : Scheme.{0}} (e : W ⟶ affineSpace ℂ n)

abbrev chartBase := e ≫ affineSpaceToField ℂ n
abbrev chartSpace : Variety := Over.mk (chartBase e)
abbrev chartSquare : Variety :=
  Over.mk (pullback.fst (chartBase e) (chartBase e) ≫ chartBase e)
abbrev chartFirst : chartSquare e ⟶ chartSpace e :=
  Over.homMk (pullback.fst (chartBase e) (chartBase e))
abbrev chartSecond : chartSquare e ⟶ chartSpace e :=
  Over.homMk (pullback.snd (chartBase e) (chartBase e)) pullback.condition.symm
def sectionDifference (i : Fin n) : Γ((chartSquare e).left,⊤) :=
  let t := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) ℂ))).inv (MvPolynomial.X i)
  ((chartFirst e).left ≫ e).appTop t - ((chartSecond e).left ≫ e).appTop t

end Coordinates

def coefficient : Prop :=
  ∀ (X : Variety) [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ),
    projective X → SmoothOfRelativeDimension n X.hom →
  ∀ (M : Model X (full X)), (∀ t, M.incl t = t) →
  ∀ a, Thom.powers a → ∀ u, Thom.coordinates M (a n) u →
  ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c → ∀ (C : Cross.{0})
    (r s : ℤ) (x : CyclePoint X.left r) (y : CyclePoint X.left s),
    let U := support X x.val
    let V := support X y.val
    let d : ℤ := ↑r.toNat + ↑s.toNat - n
    let S := IntersectionSupport (reducedClosureι x.val) (reducedClosureι y.val)
    ProperIn S d → ∀ (v : X.left), v ∈ genericPointsIn S → HasDimension (pointDim v) d →
    let T := support X v
    ∀ (H₁ : Model U (full U)) (H₂ : Model V (full V)) (H₃ : Model T (full T)),
      (∀ t, H₁.incl t = t) → (∀ t, H₂.incl t = t) → (∀ t, H₃.incl t = t) →
    ∀ α β γ, Positive H₁ r.toNat α → Positive H₂ s.toNat β → Positive H₃ d.toNat γ →
    ∀ (i : full U ⟶ full X) (j : full V ⟶ full X),
      (∀ t, i.map t = Analytification.push (inclusion X x.val) t) →
      (∀ t, j.map t = Analytification.push (inclusion X y.val) t) →
    ∀ (h : Cap.Good (locus i j)) (R : Variety), IsReduced R.left →
    ∀ (k : R ⟶ X), IsClosedImmersion k.left → range k.left.base = S →
    ∀ (N : Model R (Cap.out (locus i j))),
      (∀ t, i.map (N.incl t).val.1 = Analytification.push k t) →
    ∀ (b : T ⟶ R), IsClosedImmersion b.left → b.left ≫ k.left = reducedClosureι v →
    ∀ (l : full T ⟶ Cap.out (locus i j)),
      (∀ t, l.map t = N.incl (Analytification.push b t)) →
    ∀ (o : R.left), k.left o = v →
    let p := X.hom
    let z := pullback.diagonal p v
    ∀ (W : X.left.Opens), v ∈ W → ∀ (e : W.toScheme ⟶ affineSpace ℂ n),
      Etale e → ∀ (he : e ≫ affineSpaceToField ℂ n = W.ι ≫ p),
      let f := e ≫ affineSpaceToField ℂ n
      let g := pullback.map f f p p W.ι W.ι (𝟙 _) (by simp [f, he]) (by simp [f, he])
      ∀ (hg : IsOpenImmersion g),
        let sections := List.ofFn fun i => (g.appIso ⊤).inv (sectionDifference e i)
        ∀ (m : ℤ) (q : ↥(pullback p p)) (D : (pullback p p).Opens),
          IsAffineOpen D → z ∈ D → D ≤ g ''ᵁ ⊤ →
          closure ({q} : Set ↥(pullback p p)) =
            (pullback.fst p p ⁻¹' Set.range (reducedClosureι x.val)) ∩
            (pullback.snd p p ⁻¹' Set.range (reducedClosureι y.val)) →
          Spread.GeometricCuts z d.toNat D sections q m →
          (∀ b ∈ D, (b ∈ closure {q} ∧ ∀ r ∈ sections, b ∉ (pullback p p).basicOpen r) ↔
            b ∈ closure {z}) →
        ∀ w : H (Cap.out (locus i j)) (2*d.toNat : ℕ),
          HEq w (c _ h (2*n) _ (pull (back i j) _ u)
            (cross C _ _ (2*r.toNat) (2*s.toNat) α β)) →
          ∃ O : R.left.Opens, o ∈ O ∧ ∀ t : Points R, underlying t ∈ O →
            valueAt N d.toNat w t = m • valueAt N d.toNat (Betti.push l _ γ) t

end GeoVolumeTwo.Betti.DiagonalGerm
