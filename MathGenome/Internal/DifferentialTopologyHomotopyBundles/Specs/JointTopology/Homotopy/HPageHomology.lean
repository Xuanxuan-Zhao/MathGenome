import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPages

namespace JointTopology.HPages.FilteredChain
noncomputable section
universe u
variable (A B : FilteredChain.{u})

structure FilteredMap where
  f : ∀ n, A.C n →+ B.C n
  comm : ∀ n m h x, f m (A.d n m h x) = B.d n m h (f n x)
  filtered : ∀ p n, A.F p n ≤ (B.F p n).comap (f n)

variable {A B}
def FilteredMap.onZ (g : A.FilteredMap B) (r p n : ℤ) : A.Z r p n →+ B.Z r p n :=
  ((g.f n).comp (A.Z r p n).subtype).codRestrict _ fun x => by
    refine ⟨g.filtered _ _ x.property.1, ?_⟩
    change B.d _ _ rfl (g.f n x.val) ∈ B.F _ _
    rw [← g.comm]
    exact g.filtered _ _ x.property.2

variable (A)
def lower (p n : ℤ) := (A.F (p-1) n).comap (A.F p n).subtype
abbrev layer (p n : ℤ) := A.F p n ⧸ A.lower p n

def layerD (p n m : ℤ) (h : m = n-1) : A.layer p n →+ A.layer p m :=
  QuotientAddGroup.map _ _
    (((A.d n m h).comp (A.F p n).subtype).codRestrict _ fun x =>
      A.preserves p n m h x.property)
    (fun _ hx => A.preserves (p-1) n m h hx)

abbrev layerH (p n : ℤ) :=
  let out := A.layerD p n (n-1) rfl
  let inc := A.layerD p (n+1) n (by omega)
  out.ker ⧸ inc.range.comap out.ker.subtype

def layerRep (p n : ℤ) (x : A.Z 1 p n) : A.layer p n :=
  QuotientAddGroup.mk' _ ⟨x.val, x.property.1⟩

def forgetStep (r p n : ℤ) (x : A.Z (r+1) p n) : A.Z r p n :=
  ⟨x.val, x.property.1, A.mono (show p-(r+1) ≤ p-r by omega) _ x.property.2⟩

def differentialLaws : Prop :=
  ∀ (C : FilteredChain.{u}) (r p n s m : ℤ) (hs : s = p-r) (hm : m = n-1),
    (∀ x : C.Z r p n, C.differential r p n s m hs hm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (C.cycleD r p n s m hs hm x)) ∧
    (∀ y : C.E r p n, C.differential r s m (s-r) (m-1) rfl rfl
      (C.differential r p n s m hs hm y) = 0)

def naturality : Prop :=
  ∀ (C D : FilteredChain.{u}) (g : C.FilteredMap D),
    ∃ f : ∀ r p n, C.E r p n →+ D.E r p n,
      (∀ r p n (x : C.Z r p n), f r p n (QuotientAddGroup.mk x) =
        QuotientAddGroup.mk (g.onZ r p n x)) ∧
      (∀ r p n s m hs hm y, f r s m (C.differential r p n s m hs hm y) =
        D.differential r p n s m hs hm (f r p n y))

/-- The connecting morphism lifts a relative cycle and reduces its boundary
in the preceding layer, as in paper.tex L8577. -/
def firstPage : Prop :=
  ∀ C : FilteredChain.{u},
    ∃ (e : ∀ p n, C.E 1 p n ≃+ C.layerH p n)
      (δ : ∀ p n, C.layerH p n →+ C.layerH (p-1) (n-1)),
      (∀ p n (x : C.Z 1 p n), ∃ c : (C.layerD p n (n-1) rfl).ker,
        c.val = C.layerRep p n x ∧ QuotientAddGroup.mk c = e p n (QuotientAddGroup.mk x)) ∧
      (∀ p n (x : C.Z 1 p n) (c : (C.layerD p n (n-1) rfl).ker),
        c.val = C.layerRep p n x →
        ∃ b : (C.layerD (p-1) (n-1) (n-1-1) rfl).ker,
          b.val = C.layerRep _ _ (C.cycleD 1 p n (p-1) (n-1) rfl rfl x) ∧
          δ p n (QuotientAddGroup.mk c) = QuotientAddGroup.mk b) ∧
      (∀ p n y, δ p n (e p n y) =
        e (p-1) (n-1) (C.differential 1 p n (p-1) (n-1) rfl rfl y))

def pageStep : Prop :=
  ∀ (C : FilteredChain.{u}) (r p n : ℤ), 1 ≤ r →
    ∃ e : C.E (r+1) p n ≃+ C.pageHomology r p n,
      ∀ x : C.Z (r+1) p n, ∃ c : (C.differential r p n (p-r) (n-1) rfl rfl).ker,
        c.val = QuotientAddGroup.mk (C.forgetStep r p n x) ∧
        QuotientAddGroup.mk c = e (QuotientAddGroup.mk x)

end
end JointTopology.HPages.FilteredChain
