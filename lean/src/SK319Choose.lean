import SK314End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal
open Read366 Profile366 Fontaine93
set_option maxHeartbeats 9500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 600

/-- The same presentation must both satisfy the budget and supply
its own outstanding scalar interval tests. -/
def usable319 (x y : E) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Even n ∧
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (d : Presentation x y P S L n) (hd : d.Regular),
      d.WithinBudget ∧ ∀ b : Stage d, inputs d b → remaining312 d hd b

theorem packet319 (h : usable319 x y) : HasPacket x y := by
  obtain ⟨n,hn,he,I,J,M,_,_,_,p,hp,hb,_⟩ := h
  exact ⟨n,hn,he,I,J,M,inferInstance,inferInstance,inferInstance,p,hp,hb⟩

/-- Choose one field and one presentation, before selecting a stable family. -/
def marked319 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y →
    ∀ A : ℤ, A ≤ -(2^60) → ∀ Z u : F, Z^2+Z+1=0 → FullPoly (A:F) u=0 →
    x/y = (1-u)/(Z-Z^2*u) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : Algebra F K) (_ : IsScalarTower ℚ F K),
        Imaginary K ∧ usable319 (incl F K x) (incl F K y)

theorem fromMarked319 (h : markedScalars314) : marked319 := by
  intro F _ _ _ hi a b hx A hA Z u hz hu ha
  obtain ⟨K,_,_,_,_,_,hi',hb⟩ := packets F hi a b hx
  have hZ : (incl F K Z)^2 + incl F K Z + 1 = 0 := by
    simpa using congrArg (incl F K) hz
  have hU : FullPoly (A:K) (incl F K u) = 0 := by
    simpa [FullPoly,map_ofNat] using congrArg (incl F K) hu
  have hs := h K hi' _ _ (nonrational_lift K hx) hb A hA _ _ hZ hU
    (by simpa using congrArg (incl F K) ha)
  obtain ⟨m,hm,he,I,J,M,_,_,_,p,hd,hb⟩ := hb
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hi',m,hm,he,I,J,M,inferInstance,inferInstance,inferInstance,p,hd,hb,hs m hm he I J M p hd⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.usable319
#print axioms Erdos366.Skeleton.Neutral.packet319
#print axioms Erdos366.Skeleton.Neutral.marked319
#print axioms Erdos366.Skeleton.Neutral.fromMarked319
